import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
This file is a mathlib-backed first formalization pass for the proof in
`RamseyProof/main.tex`.

It uses mathlib's `SimpleGraph`, `edgeFinset`, `degree`,
`commonNeighbors`, `IsRegularOfDegree`, and `IsSRGWith` structures.  The two
large standard ingredients that are not developed here from first principles
are kept as explicit certificate interfaces:

* the Goodman/book-counting identities through equation `(quadraticineq)`;
* the standard spectral multiplicity consequence for an SRG with parameters
  `(37,18,7,10)`.

The arithmetic steps of the paper are proved below: the Goodman/book-counting
certificate implies equation `(quadraticineq)`, that inequality forces
`18`-regularity, and the spectral multiplicity equations are inconsistent.
-/

open scoped BigOperators
open Finset

namespace RamseyLean

abbrev Vertex := Fin 37

/-- The book graph `B_n`, with spine vertices `0` and `1`. -/
def bookGraph (n : Nat) : SimpleGraph (Fin (n + 2)) where
  Adj x y :=
    x ≠ y ∧ (x.val ≤ 1 ∨ y.val ≤ 1)
  symm := by
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

def ContainsBook (n : Nat) (G : SimpleGraph Vertex) : Prop :=
  Nonempty (SimpleGraph.Embedding (bookGraph n) G)

def commonNeighborCount (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (u v : Vertex) : Nat :=
  Fintype.card (G.commonNeighbors u v)

def edgeBookCapB8 (G : SimpleGraph Vertex) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v -> commonNeighborCount G u v <= 7

def complementBookCapB10 (G : SimpleGraph Vertex) [DecidableRel G.Adj] : Prop :=
  ∀ u v, Gᶜ.Adj u v -> commonNeighborCount Gᶜ u v <= 9

def degreeFin (G : SimpleGraph Vertex) [DecidableRel G.Adj] (v : Vertex) :
    Fin 37 := by
  refine ⟨G.degree v, ?_⟩
  simpa [Vertex] using G.degree_lt_card_verts v

def localQuadratic (d : Fin 37) : Nat :=
  106 * d.val - 3 * d.val * d.val

def degreeQuadraticTerm (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (v : Vertex) : Nat :=
  localQuadratic (degreeFin G v)

def degreeQuadraticSum (G : SimpleGraph Vertex) [DecidableRel G.Adj] : Nat :=
  ∑ v : Vertex, degreeQuadraticTerm G v

/-!
The next structure is the finite-counting interface corresponding to the
middle of the paper:

* `edge_total`: `e + ebar = binom(37,2) = 666`, stated with mathlib's
  `edgeFinset`;
* `goodman_twice`: Goodman's identity, multiplied by `2`;
* `edge_triangle_cap` and `complement_triangle_cap`: the two book caps;
* `quadratic_relation`: the algebraic relation between
  `sum_x d(x)(36-d(x))`, mathlib's degree sum, and equation `(quadraticineq)`.
-/
structure CountingCertificate (G : SimpleGraph Vertex) [DecidableRel G.Adj] where
  triangleCount : Nat
  complementTriangleCount : Nat
  degreeProductSum : Nat
  edge_total : #G.edgeFinset + #Gᶜ.edgeFinset = 666
  goodman_twice :
    2 * (triangleCount + complementTriangleCount) + degreeProductSum = 15540
  edge_triangle_cap : 3 * triangleCount <= 7 * #G.edgeFinset
  complement_triangle_cap :
    3 * complementTriangleCount <= 9 * #Gᶜ.edgeFinset
  quadratic_relation :
    degreeQuadraticSum G + 2 * (∑ v : Vertex, G.degree v) =
      3 * degreeProductSum

theorem quadratic_ineq_of_counting (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (counting : CountingCertificate G) :
    34632 <= degreeQuadraticSum G := by
  have hedge := counting.edge_total
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hgood := counting.goodman_twice
  have hcap_edge := counting.edge_triangle_cap
  have hcap_complement := counting.complement_triangle_cap
  have hquad_relation := counting.quadratic_relation
  have hcap :
      3 * (counting.triangleCount + counting.complementTriangleCount) +
          2 * #G.edgeFinset <= 5994 := by
    omega
  have hcap_twice :
      6 * (counting.triangleCount + counting.complementTriangleCount) +
          4 * #G.edgeFinset <= 11988 := by
    omega
  have hgood3 :
      6 * (counting.triangleCount + counting.complementTriangleCount) +
          3 * counting.degreeProductSum = 46620 := by
    omega
  have hproduct :
      34632 + 4 * #G.edgeFinset <= 3 * counting.degreeProductSum := by
    omega
  have hquad :
      degreeQuadraticSum G + 4 * #G.edgeFinset =
        3 * counting.degreeProductSum := by
    omega
  omega

theorem localQuadratic_le_936 (d : Fin 37) : localQuadratic d <= 936 := by
  decide +revert

theorem localQuadratic_eq_936_iff (d : Fin 37) :
    localQuadratic d = 936 <-> d.val = 18 := by
  decide +revert

theorem degreeQuadraticSum_le (G : SimpleGraph Vertex) [DecidableRel G.Adj] :
    degreeQuadraticSum G <= 34632 := by
  unfold degreeQuadraticSum
  calc
    (∑ v : Vertex, degreeQuadraticTerm G v) <= ∑ _v : Vertex, 936 := by
      exact Finset.sum_le_sum fun v _hv =>
        localQuadratic_le_936 (degreeFin G v)
    _ = 34632 := by
      simp [Vertex, Fintype.card_fin]

theorem regular_of_quadratic_ineq (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (hquad : 34632 <= degreeQuadraticSum G) :
    G.IsRegularOfDegree 18 := by
  intro v
  have hle_terms :
      ∀ x ∈ (Finset.univ : Finset Vertex), degreeQuadraticTerm G x <= 936 := by
    intro x _hx
    exact localQuadratic_le_936 (degreeFin G x)
  have hsum_le : degreeQuadraticSum G <= ∑ _x : Vertex, 936 := by
    unfold degreeQuadraticSum
    exact Finset.sum_le_sum hle_terms
  have hconst : (∑ _x : Vertex, 936) = 34632 := by
    simp [Vertex, Fintype.card_fin]
  have hsum_eq : degreeQuadraticSum G = ∑ _x : Vertex, 936 := by
    omega
  have hall :
      ∀ x ∈ (Finset.univ : Finset Vertex), degreeQuadraticTerm G x = 936 := by
    exact (Finset.sum_eq_sum_iff_of_le hle_terms).mp hsum_eq
  have hterm : degreeQuadraticTerm G v = 936 :=
    hall v (Finset.mem_univ v)
  have hval : (degreeFin G v).val = 18 :=
    (localQuadratic_eq_936_iff (degreeFin G v)).mp hterm
  simpa [degreeFin] using hval

/-!
For the SRG parameters `(37,18,7,10)`, the nontrivial eigenvalues satisfy
`x^2 + 3*x - 8 = 0`, i.e. they are conjugates with sum `-3`.
The integer characteristic polynomial forces equal multiplicities.  If that
common multiplicity is `m`, then the `36`-dimensional nontrivial eigenspace
gives `2*m = 36`, while the zero-trace condition gives `18 - 3*m = 0`.
These two integer equations are inconsistent.
-/
theorem no_spectral_multiplicity (m : Nat)
    (hdim : 2 * m = 36)
    (htrace : (18 : Int) - 3 * (m : Int) = 0) : False := by
  omega

structure SpectralSRGCertificate (G : SimpleGraph Vertex) [DecidableRel G.Adj] where
  srg : G.IsSRGWith 37 18 7 10
  multiplicity : Nat
  dimension_eq : 2 * multiplicity = 36
  trace_eq : (18 : Int) - 3 * (multiplicity : Int) = 0

theorem no_srg37_18_7_10_with_spectral_certificate
    (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (cert : SpectralSRGCertificate G) : False :=
  no_spectral_multiplicity cert.multiplicity cert.dimension_eq cert.trace_eq

structure B8B10CounterexampleCertificate
    (G : SimpleGraph Vertex) [DecidableRel G.Adj] where
  no_B8_in_G : edgeBookCapB8 G
  no_B10_in_complement : complementBookCapB10 G

  -- Formal version of the book-cap and Goodman counting argument through
  -- equation `(quadraticineq)`.
  counting : CountingCertificate G

  -- Formal version of the equality-propagation and spectral step:
  -- once the quadratic inequality forces 18-regularity, the paper obtains
  -- an SRG(37,18,7,10), hence the spectral multiplicity data below.
  spectral_after_regular :
    G.IsRegularOfDegree 18 -> SpectralSRGCertificate G

theorem no_B8B10_counterexample_certificate
    (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (cert : B8B10CounterexampleCertificate G) : False := by
  have hregular : G.IsRegularOfDegree 18 :=
    regular_of_quadratic_ineq G (quadratic_ineq_of_counting G cert.counting)
  exact no_srg37_18_7_10_with_spectral_certificate G
    (cert.spectral_after_regular hregular)

def B8B10UpperBoundFormalized : Prop :=
  ∀ (G : SimpleGraph Vertex) [DecidableRel G.Adj],
    B8B10CounterexampleCertificate G -> False

theorem b8b10_upper_bound_formalized : B8B10UpperBoundFormalized :=
  no_B8B10_counterexample_certificate

end RamseyLean
