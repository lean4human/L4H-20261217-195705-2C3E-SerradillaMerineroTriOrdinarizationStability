-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability
import Batteries.Tactic.OpenPrivate


open D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability
  (t3Count t3Count_stabilizes)
open D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability.Internal
  (nongapsUpTo mem_nongapsUpTo)

open private HasGenus t3Depth ThreeLargestGaps thirdGapSwap T3Eligible T3Family finite_t3Family
  from D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability


private theorem genus_iff (S : AddSubmonoid ℕ) (g : ℕ) :
    ((serradillaGaps S).Finite ∧ (serradillaGaps S).ncard = g) ↔ HasGenus S g := by
  classical
  unfold HasGenus
  constructor
  · rintro ⟨hFinite, hCard⟩
    refine ⟨hFinite.toFinset, ?_, ?_⟩
    · intro n
      exact hFinite.mem_toFinset
    · exact (Set.ncard_eq_toFinset_card (serradillaGaps S) hFinite).symm.trans hCard
  · rintro ⟨G, hG, hCard⟩
    have hSet : serradillaGaps S = (G : Set ℕ) := by
      ext n
      exact (hG n).symm
    rw [hSet, Set.ncard_coe_finset]
    exact ⟨G.finite_toSet, hCard⟩

private theorem depth_eq (S : AddSubmonoid ℕ) (g : ℕ) :
    (serradillaDepthSet S g).ncard = t3Depth S g := by
  have hSet : serradillaDepthSet S g = ↑((nongapsUpTo S (g - 2)).erase 0) := by
    ext n
    simp only [serradillaDepthSet, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_erase,
      mem_nongapsUpTo, Nat.pos_iff_ne_zero]
  unfold t3Depth
  rw [hSet, Set.ncard_coe_finset]

private theorem family_eq (g r : ℕ) :
    {S : AddSubmonoid ℕ | serradillaEligible g r S} = {S : AddSubmonoid ℕ | T3Eligible g r S} := by
  ext S
  change serradillaEligible g r S ↔ T3Eligible g r S
  simp only [serradillaEligible, T3Eligible, genus_iff, depth_eq, ThreeLargestGaps, thirdGapSwap]

private theorem serradillaCount_eq (g r : ℕ) : serradillaCount g r = t3Count g r := by
  unfold serradillaCount
  rw [family_eq]
  change Nat.card (T3Family g r) = t3Count g r
  exact @Nat.card_eq_fintype_card (T3Family g r)
    (@Fintype.ofFinite (T3Family g r) (finite_t3Family g r))


theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro j
  refine ⟨6 * j + 18, t3Count (6 * j + 18) ((6 * j + 18) / 2 - 2 - j), ?_⟩
  intro g hg
  rw [serradillaCount_eq]
  exact t3Count_stabilizes j hg

