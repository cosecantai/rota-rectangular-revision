module

public import RotaRectangular.Vacancy
public import RotaRectangular.Core

/-! The vacancy argument for actual matroids. The column matroids may
even use different projections from the shared set of occurrences. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular

variable {m n r : ℕ} {α : Type*}

/-- Each column has its own matroid and projection. An occurrence can be
used in just one column, and every input row is a basis for every column. -/
theorem vacancyColumns (M : Fin m → Matroid α) (π : Fin m → Occ m r → α)
    (width : 4*r ≤ m + 3) (rank : ∀ j, (M j).eRank = r)
    (rows : ∀ j i, (M j).IsBase (Set.range fun k => π j (i,k))) :
    ∃ Q : Fin m → Finset (Occ m r), Partition univ Q ∧ ∀ j : Fin m, (Q j).card = r ∧
      Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(Q j) ∧
      Set.InjOn (π j) ↑(Q j) ∧ (M j).IsBase (π j '' (Q j : Set (Occ m r))) := by
  have law (j : Fin m) := rankOfRows (M j) (π j) ((Nat.zero_le j.val).trans_lt j.isLt)
    (rank j) (rows j)
  obtain ⟨Q,part,cols⟩ := Vacancy.partition law width
  refine ⟨Q,part,fun j => ?_⟩
  obtain ⟨size,inj,ind⟩ := cols j
  have hr : (M j).eRk (π j '' (Q j : Set (Occ m r))) = (Q j).card := by
    rw [← occRank_cast,ind,size]
  have same : (π j '' (Q j : Set (Occ m r))).encard = (Q j : Set (Occ m r)).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact (M j).eRk_le_encard _
  have hfin := (Q j).finite_toSet.image (π j)
  have hind : (M j).Indep (π j '' (Q j : Set (Occ m r))) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨size,inj,(Q j).finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,size])⟩

/-- Indexed single-matroid version with all occurrences distinguished. -/
theorem vacancyRectangular (M : Matroid α) (π : Occ m r → α)
    (width : 4*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k))) :
    ∃ Q, Rainbow M π Q :=
  vacancyColumns (fun _ => M) (fun _ => π) width (fun _ => rank) (fun _ => rows)

/-- The partition theorem for m arbitrary input bases of a rank-r matroid. -/
theorem vacancyBases (M : Matroid α) (B : Fin m → Finset α)
    (width : 4*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Occ m r → α, (∀ i, Function.Injective (fun k => π (i,k)) ∧
      Set.range (fun k => π (i,k)) = ↑(B i)) ∧ ∃ Q, Rainbow M π Q := by
  have card (i : Fin m) : (B i).card = r := by
    have e := (rows i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  obtain ⟨π,enum⟩ := enumerateRows B card
  refine ⟨π,fun i => ⟨?_,enum i⟩,vacancyRectangular M π width rank ?_⟩
  · classical
    have eq : univ.image (fun k => π (i,k)) = B i := by
      apply coe_injective
      rw [coe_image,coe_univ,Set.image_univ,enum]
    have h := (card_image_iff (s := univ) (f := fun k => π (i,k))).mp
      (by rw [eq,card,card_univ,Fintype.card_fin])
    exact fun _ _ e => h (mem_univ _) (mem_univ _) e
  · intro i
    rw [enum]
    exact rows i

/-- Common-set corollary, including zero residual rank and the empty square. -/
theorem vacancyCommonCore (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i : Set α))
    (common : ∀ i, K ⊆ B i) (large : 3*n ≤ 4*K.card + 3) : Grid M B := by
  have size (i : Fin n) : (B i).card = n := by
    have e := (base i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  by_cases hn : 0 < n
  · have le := card_le_card (common ⟨0,hn⟩)
    rw [size] at le
    have w : 4 * (n - K.card) ≤ n + 3 := by omega
    exact coreOfRainbow M B K base size common (Nat.sub_add_cancel le)
      (fun _ N π rank rows => vacancyRectangular N π w rank rows)
  have : IsEmpty (Fin n) := ⟨fun i => hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,fun j => isEmptyElim j⟩

end RotaRectangular
