-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.SpectralGraph.Cographs.CographDistanceMultiplicity

open SimpleGraph
open CographDistanceSharpness
open D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree (Cotree cutGraph)
open D5.S3.Combinatorics.SpectralGraph.CographDistanceCotree
  (JoinRootCriterion pairing_oneVector distanceMultiplicity_eq_width_iff_joinRoot)
open scoped BigOperators

private theorem joinCriterion_iff_upstream {V : Type} [Finite V] {G : SimpleGraph V}
    (kind : (cutGraph G true).ConnectedComponent → Option Bool)
    (child : ∀ C, Cotree (G.induce C.supp) (kind C)) (x : ℝ) :
    joinCriterion G x ↔ JoinRootCriterion G kind x := by
  classical
  let : Fintype (cutGraph G true).ConnectedComponent := Fintype.ofFinite _
  let parts : Finset (cutGraph G true).ConnectedComponent :=
    Finset.univ.filter fun C => kind C ≠ none
  have hparts : (Finset.univ.filter fun C : (cutGraph G true).ConnectedComponent => Nontrivial C.supp)
      = parts := by
    ext C
    simp only [parts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (child C).nontrivial_iff
  unfold joinCriterion JoinRootCriterion
  erw [hparts]
  constructor
  · rintro ⟨C, hC, hl, hn, g, hy, hg, heq⟩
    refine ⟨C, hC, hl, ?_, hn, g, ⟨hy, ?_⟩, heq⟩
    · intro u
      rw [Cotree.universal_iff_leaf_child kind child]
      have hm : (cutGraph G true).connectedComponentMk u ∈ parts ↔
          kind ((cutGraph G true).connectedComponentMk u) ≠ none := by
        simp [parts]
      erw [show parts = {C} from hC, Finset.mem_singleton] at hm
      simpa only [not_not] using not_congr hm.symm
    · intro y hy'
      exact (@pairing_oneVector C.supp (Fintype.ofFinite _) y).trans (hg y hy')
  · rintro ⟨C, hC, hl, _, hn, g, ⟨hy, hg⟩, heq⟩
    refine ⟨C, hC, hl, hn, g, hy, ?_, heq⟩
    intro y hy'
    exact (@pairing_oneVector C.supp (Fintype.ofFinite _) y).symm.trans (hg y hy')

private theorem characterization {V : Type} [Finite V] {G : SimpleGraph V}
    (hc : G.Connected) (hP : ¬(pathGraph 4).IsIndContained G) :
    (∃ x, eligible x ∧ multiplicity G x = width G) ↔
      width G = 1 ∨ (1 < width G ∧ ∃ x, eligible x ∧ joinCriterion G x) := by
  have h := D5.S3.Combinatorics.SpectralGraph.CographDistanceMultiplicity.result.1 hc hP
  constructor
  · intro hAttains
    rcases h.mp hAttains with hw | ⟨hw, _, kind, _, child, x, _, hx, hr⟩
    · exact Or.inl hw
    · exact Or.inr ⟨hw, x, hx, (joinCriterion_iff_upstream kind child x).mpr hr⟩
  · rintro (hw | ⟨hw, x, hx, hr⟩)
    · exact h.mpr (Or.inl hw)
    · let : Nonempty V := hc.nonempty
      have : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun hSub => by
        have := hSub
        have hOne : width G = 1 :=
          D5.S3.Combinatorics.SpectralGraph.CographVicinalWidth.width_singleton G
        omega
      obtain ⟨t⟩ := Cotree.exists_join_root hc hP
      cases t with
      | node _ arity kind alternates child =>
        exact ⟨x, hx, (distanceMultiplicity_eq_width_iff_joinRoot hc hP hw
          arity kind alternates child hx).mpr ((joinCriterion_iff_upstream kind child x).mp hr)⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun hc hP => characterization hc hP, ?_⟩
  intro s hs
  rw [Nat.card_eq_fintype_card]
  exact D5.S3.Combinatorics.SpectralGraph.CographDistanceMultiplicity.result.2 s hs
