module
public import RotaRectangular.VacancyTheorem

/-! Separate column matroids on a common label set. The caller gives
the input bases directly, without a choice of occurrence indexing. -/
@[expose] public section
open Finset
namespace RotaRectangular

theorem separateBases {α : Type*} {m r : ℕ}
    (M : Fin m → Matroid α) (B : Fin m → Finset α)
    (width : 4*r ≤ m + 3) (rank : ∀ j, (M j).eRank = r)
    (rows : ∀ j i, (M j).IsBase (B i : Set α)) :
    ∃ π : Fin m × Fin r → α,
      (∀ i, Function.Injective (fun k => π (i,k)) ∧
        Set.range (fun k => π (i,k)) = (B i : Set α)) ∧
      ∃ Q : Fin m → Finset (Fin m × Fin r),
        (∀ e : Fin m × Fin r, ∃! j, e ∈ Q j) ∧
        ∀ j, (Q j).card = r ∧
          Set.InjOn (Prod.fst : Fin m × Fin r → Fin m) ↑(Q j) ∧
          Set.InjOn π ↑(Q j) ∧ (M j).IsBase (π '' (Q j : Set (Fin m × Fin r))) := by
  have card (i : Fin m) : (B i).card = r := by
    have e := (rows i i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  obtain ⟨π,enum⟩ := enumerateRows B card
  have input (j i : Fin m) : (M j).IsBase (Set.range fun k => π (i,k)) := by
    rw [enum]
    exact rows j i
  obtain ⟨Q,h,cols⟩ := vacancyColumns M (fun _ => π) width rank input
  refine ⟨π,fun i => ⟨?_,enum i⟩,Q,fun e => h.2 e (mem_univ _),cols⟩
  classical
  have eq : univ.image (fun k => π (i,k)) = B i := by
    apply coe_injective
    rw [coe_image,coe_univ,Set.image_univ,enum]
  have inj := (card_image_iff (s := univ) (f := fun k => π (i,k))).mp
    (by rw [eq,card,card_univ,Fintype.card_fin])
  exact fun _ _ e => inj (mem_univ _) (mem_univ _) e

end RotaRectangular
