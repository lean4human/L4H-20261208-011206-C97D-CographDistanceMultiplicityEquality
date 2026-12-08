import Mathlib

/-!
Definitions adapted from Trureturing, Apache-2.0.
Source revision: 5946c2135a8058501e3e5253290a7f766ae1443c.
-/

open SimpleGraph
open scoped BigOperators

noncomputable local instance (priority := high) finiteFintype (V : Type) [Finite V] : Fintype V :=
  Fintype.ofFinite V

/-- Vicinal comparison by inclusion of the open neighborhood in the closed one. -/
def CographDistanceSharpness.vicinal {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  G.neighborSet u ⊆ insert v (G.neighborSet v)

open CographDistanceSharpness in
/-- A cover by at most `k` chains, assigning each vertex to one chain. -/
def CographDistanceSharpness.hasChainCover {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u v, c u = c v → vicinal G u v ∨ vicinal G v u

open CographDistanceSharpness in
private theorem existsChainCover {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ k, hasChainCover G k := by
  classical
  exact ⟨_, Fintype.equivFin V, fun u v h => by
    obtain rfl := (Fintype.equivFin V).injective h
    exact Or.inl fun _ hx => Set.mem_insert_of_mem _ hx⟩

open CographDistanceSharpness in
/-- The Dilworth number of the vicinal preorder. -/
noncomputable def CographDistanceSharpness.width {V : Type} [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (existsChainCover G)

open Classical in
/-- Nullity over the reals of the shifted shortest-path distance matrix. -/
noncomputable def CographDistanceSharpness.multiplicity {V : Type} [Finite V] (G : SimpleGraph V) (x : ℝ) : ℕ :=
  let D : Matrix V V ℝ := Matrix.of fun u v => (G.dist u v : ℝ)
  Module.finrank ℝ (LinearMap.ker ((D - x • (1 : Matrix V V ℝ)).toEuclideanLin))

def CographDistanceSharpness.eligible (x : ℝ) : Prop :=
  x ≠ -1 ∧ x ≠ -2

open Classical in
/-- The matrix on a child of the join root, with `J` the all-ones matrix. -/
noncomputable def CographDistanceSharpness.childOperator {V : Type} [Finite V] (H : SimpleGraph V) (x : ℝ) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  ((2 - (1 : ℝ)) • J - (x + 2) • (1 : Matrix V V ℝ) - H.adjMatrix ℝ).toEuclideanLin

open Classical CographDistanceSharpness in
/-- In the complement, exactly one component has more than one vertex.
Let `H` be the graph induced by its support and `l` the number of singleton
components. The shifted child matrix has nullity one below the width of
`H`, and the coordinate sum of any solution with all-ones right-hand side
satisfies the scalar equation at the join root. -/
def CographDistanceSharpness.joinCriterion {V : Type} [Finite V] (G : SimpleGraph V) (x : ℝ) : Prop :=
  let nontrivialParts := (Finset.univ : Finset Gᶜ.ConnectedComponent).filter
    fun C => Nontrivial C.supp
  let l := (Finset.univ \ nontrivialParts).card
  ∃ C : Gᶜ.ConnectedComponent, nontrivialParts = {C} ∧ 0 < l ∧
    let H := G.induce C.supp
    let B := childOperator H x
    let e : EuclideanSpace ℝ C.supp := WithLp.toLp 2 fun _ => 1
    Module.finrank ℝ (LinearMap.ker B) + 1 = width H ∧
      ∃ g : ℝ, (∃ y, B y = e) ∧ (∀ y, B y = e → ∑ v, y v = g) ∧
        1 + g - (l : ℝ) / (x + 1) = 0

abbrev CographDistanceSharpness.FamilyVertex (s : ℕ) := Fin (3 * (s - 1)) ⊕ ((Fin s ⊕ Fin s) ⊕ Fin s)

open CographDistanceSharpness in
/-- The join of a clique of size `3 * (s - 1)` with the disjoint union of
`K_{s,s}` and `s` isolated vertices. -/
def CographDistanceSharpness.familyGraph (s : ℕ) : SimpleGraph (FamilyVertex s) :=
  (((⊤ : SimpleGraph (Fin (3 * (s - 1))))ᶜ).sum
    (((completeBipartiteGraph (Fin s) (Fin s)).sum (⊥ : SimpleGraph (Fin s)))ᶜ))ᶜ

open CographDistanceSharpness in
/-- Open Problem 14.2(ii), expressed as a characterization and an explicit
family whose strictly increasing orders are given by the displayed formula. -/
def wishpool_target_prop : Prop :=
  (∀ {V : Type} [Finite V] {G : SimpleGraph V},
    G.Connected → ¬(pathGraph 4).IsIndContained G →
      ((∃ x, eligible x ∧ multiplicity G x = width G) ↔
        width G = 1 ∨ (1 < width G ∧ ∃ x, eligible x ∧ joinCriterion G x))) ∧
  (∀ s : ℕ, 2 ≤ s →
    Nat.card (FamilyVertex s) = 6 * s - 3 ∧
    let G := familyGraph s
    G.Connected ∧ ¬(pathGraph 4).IsIndContained G ∧ width G = 2 ∧
      eligible ((s : ℝ) - 2) ∧ multiplicity G ((s : ℝ) - 2) = width G)
