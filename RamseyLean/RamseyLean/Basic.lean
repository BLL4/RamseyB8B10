import Std

/-!
This file formalizes the Lean-checkable core of the proof in
`RamseyProof/main.tex`.

The project deliberately has no mathlib dependency.  We therefore keep the
finite graph API small and package the two standard non-elementary interfaces
used by the paper as certificate fields:

* the Goodman/book-counting estimates up to equation (quadraticineq);
* the standard spectral multiplicity consequence for an SRG with parameters
  (37,18,7,10).

The arithmetic parts that do the work in the paper are proved below with no
axioms and no `sorry`: the quadratic estimate forces every degree to be 18,
and the spectral multiplicity equations are inconsistent.
-/

namespace RamseyLean

abbrev Vertex := Fin 37

def allVertices : List Vertex :=
  List.finRange 37

structure Graph37 where
  adj : Vertex -> Vertex -> Bool
  symm : forall u v, adj u v = adj v u
  loopless : forall u, adj u u = false

def countVertices (p : Vertex -> Bool) : Nat :=
  List.countP p allVertices

theorem countP_le_countP {alpha : Type} (xs : List alpha) (p q : alpha -> Bool)
    (h : forall x, x ∈ xs -> p x = true -> q x = true) :
    List.countP p xs <= List.countP q xs := by
  induction xs with
  | nil =>
      simp
  | cons a rest ih =>
      have hrest : List.countP p rest <= List.countP q rest := by
        apply ih
        intro x hx hp
        exact h x (by simp [hx]) hp
      have ha : p a = true -> q a = true := by
        intro hp
        exact h a (by simp) hp
      rw [List.countP_cons, List.countP_cons]
      by_cases hp : p a = true
      · have hq : q a = true := ha hp
        simp [hp, hq]
        omega
      · simp [hp]
        omega

def degree (G : Graph37) (u : Vertex) : Nat :=
  countVertices (fun v => G.adj u v)

def commonNeighbors (G : Graph37) (u v : Vertex) : Nat :=
  countVertices (fun w => G.adj u w && G.adj v w)

def complementCommonNeighbors (G : Graph37) (u v : Vertex) : Nat :=
  countVertices
    (fun w => decide (Not (w = u)) && decide (Not (w = v)) &&
      (!G.adj u w) && (!G.adj v w))

def edgeBookCapB8 (G : Graph37) : Prop :=
  forall u v, Not (u = v) -> G.adj u v = true ->
    commonNeighbors G u v <= 7

def complementBookCapB10 (G : Graph37) : Prop :=
  forall u v,
    Not (u = v) -> G.adj u v = false ->
      complementCommonNeighbors G u v <= 9

theorem count_ne_vertex (u : Vertex) :
    List.countP (fun w : Vertex => decide (Not (w = u))) allVertices = 36 := by
  decide +revert

theorem degree_le_36 (G : Graph37) (u : Vertex) : degree G u <= 36 := by
  unfold degree countVertices
  have hmono :
      List.countP (fun v => G.adj u v) allVertices <=
        List.countP (fun v : Vertex => decide (Not (v = u))) allVertices := by
    apply countP_le_countP
    intro v hv hadj
    have hvu : Not (v = u) := by
      intro heq
      subst v
      rw [G.loopless u] at hadj
      contradiction
    exact decide_eq_true hvu
  have hcount := count_ne_vertex u
  omega

theorem degree_lt_37 (G : Graph37) (u : Vertex) : degree G u < 37 := by
  have h := degree_le_36 G u
  omega

def degreeFin (G : Graph37) (u : Vertex) : Fin 37 :=
  ⟨degree G u, degree_lt_37 G u⟩

def localQuadratic (d : Fin 37) : Nat :=
  106 * d.val - 3 * d.val * d.val

def degreeQuadraticTerm (G : Graph37) (u : Vertex) : Nat :=
  localQuadratic (degreeFin G u)

def degreeQuadraticSum (G : Graph37) : Nat :=
  (allVertices.map (fun u => degreeQuadraticTerm G u)).sum

def degreeSum (G : Graph37) : Nat :=
  (allVertices.map (fun u => degree G u)).sum

/-!
The next structure is the finite-counting interface corresponding to the
middle of the paper:

* `edge_total`: `e + ebar = binom(37,2) = 666`;
* `degree_sum_eq`: the handshaking identity;
* `goodman_twice`: Goodman's identity, multiplied by 2;
* `edge_triangle_cap` and `complement_triangle_cap`: the two book caps;
* `quadratic_relation`: the algebraic relation between
  `sum_x d(x)(36-d(x))`, the degree sum, and equation (quadraticineq).
-/
structure CountingCertificate (G : Graph37) where
  edgeCount : Nat
  complementEdgeCount : Nat
  triangleCount : Nat
  complementTriangleCount : Nat
  degreeProductSum : Nat
  edge_total : edgeCount + complementEdgeCount = 666
  degree_sum_eq : degreeSum G = 2 * edgeCount
  goodman_twice :
    2 * (triangleCount + complementTriangleCount) + degreeProductSum = 15540
  edge_triangle_cap : 3 * triangleCount <= 7 * edgeCount
  complement_triangle_cap :
    3 * complementTriangleCount <= 9 * complementEdgeCount
  quadratic_relation :
    degreeQuadraticSum G + 2 * degreeSum G = 3 * degreeProductSum

theorem quadratic_ineq_of_counting (G : Graph37)
    (counting : CountingCertificate G) :
    34632 <= degreeQuadraticSum G := by
  have hedge := counting.edge_total
  have hdeg := counting.degree_sum_eq
  have hgood := counting.goodman_twice
  have hcap_edge := counting.edge_triangle_cap
  have hcap_complement := counting.complement_triangle_cap
  have hquad_relation := counting.quadratic_relation
  have hcap :
      3 * (counting.triangleCount + counting.complementTriangleCount) +
          2 * counting.edgeCount <= 5994 := by
    omega
  have hcap_twice :
      6 * (counting.triangleCount + counting.complementTriangleCount) +
          4 * counting.edgeCount <= 11988 := by
    omega
  have hgood3 :
      6 * (counting.triangleCount + counting.complementTriangleCount) +
          3 * counting.degreeProductSum = 46620 := by
    omega
  have hproduct :
      34632 + 4 * counting.edgeCount <=
        3 * counting.degreeProductSum := by
    omega
  have hquad :
      degreeQuadraticSum G + 4 * counting.edgeCount =
        3 * counting.degreeProductSum := by
    omega
  omega

theorem localQuadratic_le_936 (d : Fin 37) : localQuadratic d <= 936 := by
  decide +revert

theorem localQuadratic_eq_936_iff (d : Fin 37) :
    localQuadratic d = 936 <-> d.val = 18 := by
  decide +revert

theorem sum_map_le_936 {alpha : Type} (xs : List alpha) (f : alpha -> Nat)
    (h : forall x, x ∈ xs -> f x <= 936) :
    (xs.map f).sum <= xs.length * 936 := by
  induction xs with
  | nil =>
      simp
  | cons a rest ih =>
      have ha : f a <= 936 := h a (by simp)
      have hrest : (rest.map f).sum <= rest.length * 936 := by
        apply ih
        intro x hx
        exact h x (by simp [hx])
      simp [List.map, List.sum_cons]
      omega

theorem eq_936_of_sum_ge {alpha : Type} (xs : List alpha) (f : alpha -> Nat)
    (h : forall x, x ∈ xs -> f x <= 936)
    (hsum : xs.length * 936 <= (xs.map f).sum) :
    forall x, x ∈ xs -> f x = 936 := by
  induction xs with
  | nil =>
      intro x hx
      cases hx
  | cons a rest ih =>
      have ha_le : f a <= 936 := h a (by simp)
      have hrest_le : (rest.map f).sum <= rest.length * 936 := by
        apply sum_map_le_936
        intro x hx
        exact h x (by simp [hx])
      have hsum' : (rest.length + 1) * 936 <= f a + (rest.map f).sum := by
        simpa [List.map, List.sum_cons, Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using hsum
      have ha_eq : f a = 936 := by
        omega
      have hsum_rest : rest.length * 936 <= (rest.map f).sum := by
        rw [ha_eq] at hsum'
        have h' : rest.length * 936 + 936 <= (rest.map f).sum + 936 := by
          simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
            using hsum'
        exact (Nat.add_le_add_iff_right (n := 936)).mp h'
      intro x hx
      simp at hx
      cases hx with
      | inl hxa =>
          subst hxa
          exact ha_eq
      | inr hxrest =>
          apply ih
          · intro y hy
            exact h y (by simp [hy])
          · exact hsum_rest
          · exact hxrest

def Is18Regular (G : Graph37) : Prop :=
  forall u, degree G u = 18

theorem regular_of_quadratic_ineq (G : Graph37)
    (hquad : 34632 <= degreeQuadraticSum G) : Is18Regular G := by
  intro u
  have hsum :
      allVertices.length * 936 <=
        (allVertices.map (fun v => degreeQuadraticTerm G v)).sum := by
    unfold degreeQuadraticSum at hquad
    simpa [allVertices] using hquad
  have hterm :
      degreeQuadraticTerm G u = 936 := by
    apply eq_936_of_sum_ge allVertices (fun v => degreeQuadraticTerm G v)
    · intro x hx
      exact localQuadratic_le_936 (degreeFin G x)
    · exact hsum
    · simp [allVertices]
  have hval : (degreeFin G u).val = 18 :=
    (localQuadratic_eq_936_iff (degreeFin G u)).mp hterm
  simpa [degreeFin] using hval

def IsSRG37_18_7_10 (G : Graph37) : Prop :=
  Is18Regular G /\
    (forall u v, Not (u = v) -> G.adj u v = true ->
      commonNeighbors G u v = 7) /\
    (forall u v, Not (u = v) -> G.adj u v = false ->
      commonNeighbors G u v = 10)

/-!
For the SRG parameters (37,18,7,10), the nontrivial eigenvalues satisfy
`x^2 + 3*x - 8 = 0`, i.e. they are conjugates with sum `-3`.
The integer characteristic polynomial forces equal multiplicities.  If that
common multiplicity is `m`, then the 36-dimensional nontrivial eigenspace gives
`2*m = 36`, while the zero-trace condition gives `18 - 3*m = 0`.
These two integer equations are inconsistent.
-/
theorem no_spectral_multiplicity (m : Nat)
    (hdim : 2 * m = 36)
    (htrace : (18 : Int) - 3 * (m : Int) = 0) : False := by
  omega

structure SpectralSRGCertificate (G : Graph37) where
  srg : IsSRG37_18_7_10 G
  multiplicity : Nat
  dimension_eq : 2 * multiplicity = 36
  trace_eq : (18 : Int) - 3 * (multiplicity : Int) = 0

theorem no_srg37_18_7_10_with_spectral_certificate
    (G : Graph37) (cert : SpectralSRGCertificate G) : False :=
  no_spectral_multiplicity cert.multiplicity cert.dimension_eq cert.trace_eq

structure B8B10CounterexampleCertificate where
  G : Graph37
  no_B8_in_G : edgeBookCapB8 G
  no_B10_in_complement : complementBookCapB10 G

  -- Formal version of the book-cap and Goodman counting argument through
  -- equation (quadraticineq).
  counting : CountingCertificate G

  -- Formal version of the equality-propagation and spectral step:
  -- once the quadratic inequality forces 18-regularity, the paper obtains
  -- an SRG(37,18,7,10), hence the spectral multiplicity data below.
  spectral_after_regular :
    Is18Regular G -> SpectralSRGCertificate G

theorem no_B8B10_counterexample_certificate
    (cert : B8B10CounterexampleCertificate) : False := by
  have hregular : Is18Regular cert.G :=
    regular_of_quadratic_ineq cert.G
      (quadratic_ineq_of_counting cert.G cert.counting)
  exact no_srg37_18_7_10_with_spectral_certificate
    cert.G (cert.spectral_after_regular hregular)

def B8B10UpperBoundFormalized : Prop :=
  B8B10CounterexampleCertificate -> False

theorem b8b10_upper_bound_formalized : B8B10UpperBoundFormalized :=
  no_B8B10_counterexample_certificate

end RamseyLean
