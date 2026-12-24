module
public import RotaRectangular.VacancyTheorem
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular.Vacancy
variable {m r : ℕ} {ρ : Ranks m r} {P Q D : Board m r} {R : Finset (Occ m r)}
  {f : Occ m r → Fin m} {j b : Fin m} {x : Occ m r}

/-- Induction along the original entries lost at a column. Every link
has a surviving assignment that separates the lost element. -/
def History (ρ : Ranks m r) (P : Board m r) (R : Finset (Occ m r))
    (f : Occ m r → Fin m) (D : Board m r) : Prop :=
  ∀ j (H : Finset (Occ m r) → Prop),
    (∀ T, ρ j T = r → H T) →
    (∀ L x Q, Witness ρ P R f D j Q → x ∉ cl (ρ j) (Q j ∪ L) →
       H (insert x L) → H L) → H (P j \ R)

theorem startHistory (law : ∀ j, RowRank m r (ρ j))
    {D : Board m r} {f : Occ m r → Fin m} (s : Search ρ P ∅ f D) :
    History ρ P ∅ f D := by
  intro j H base step
  rw [sdiff_empty]
  suffices ∀ L, P j ⊆ L → H L by exact this _ Subset.rfl
  suffices aux : ∀ d : ℕ, ∀ L, r ≤ ρ j L + d → P j ⊆ L → H L by
    exact fun L => aux r L (by omega)
  intro d
  induction d with
  | zero =>
    intro L le _
    exact base L (le_antisymm (((law j).mono (subset_univ _)).trans_eq (law j).full) (by omega))
  | succ d ih =>
    intro L le sub
    by_cases full : ρ j L = r
    · exact base L full
    have ex : ∃ x, x ∉ cl (ρ j) L := by
      by_contra! hall
      have eq : cl (ρ j) L = univ := eq_univ_of_forall hall
      exact full (by rw [← cl_rank (law j).toRankLaw L,eq,(law j).full])
    obtain ⟨x,hx⟩ := ex
    obtain ⟨Q,w,out⟩ := s.expose j x (by
      rw [sdiff_empty]
      exact fun h' => hx (cl_mono (law j).toRankLaw sub h'))
    have small : Q j ⊆ L := by
      intro e he
      rcases w.place j e he with a|a
      · exact sub a
      · exact False.elim (notMem_empty _ a.1)
    refine step L x Q w (by rwa [union_eq_right.mpr small]) (ih _ ?_ (sub.trans (subset_insert _ _)))
    have more := ((law j).mono (subset_insert x L)).lt_of_ne (Ne.symm (mt mem_cl.mpr hx))
    omega

theorem nextHistory (s : History ρ P R f D) (law : ∀ j, RowRank m r (ρ j))
    (hP : Good ρ P) (hx : x ∈ P j) (new : x ∉ R) (w : Witness ρ P R f D b Q)
    (free : x.1 ∉ (Q b).image Prod.fst) (inc : x ∉ cl (ρ b) (Q b)) :
    History ρ P (insert x R) (Function.update f x b) (grow D j ((Q j).erase x)) := by
  intro k H base step
  have sub : P j \ insert x R ⊆ (Q j).erase x := by
    rw [residual]
    exact erase_subset_erase x (w.home j)
  have old := s k H base (fun L y T u => step L y T (u.persist law hP hx new sub))
  by_cases hk : k = j
  · subst k
    have atj := w.home j (mem_sdiff.mpr ⟨hx,new⟩)
    have ne : j ≠ b := by
      rintro rfl
      exact free (mem_image.mpr ⟨_,atj,rfl⟩)
    apply step _ x _ (w.transfer law hP hx new free inc)
    · rw [put_other ne, union_eq_left.mpr sub]
      intro hin
      have g := mem_cl.mp hin
      rw [insert_erase atj,w.good.ind] at g
      have := (law j).bound ((Q j).erase x)
      have := card_erase_add_one atj
      omega
    · rw [residual,insert_erase (show x ∈ P j \ R from mem_sdiff.mpr ⟨hx,new⟩)]
      exact old
  · rwa [hP.unchanged hx hk]

theorem finishHistory (law : ∀ j, RowRank m r (ρ j))
    (hP : Good ρ P) (opt : ∀ Q, Good ρ Q → (used Q).card ≤ (used P).card) :
    ∃ R f D, Search ρ P R f D ∧ History ρ P R f D ∧
      ∀ j Q, Witness ρ P R f D j Q → ∀ x ∉ R, x.1 ∉ (Q j).image Prod.fst →
        x ∈ cl (ρ j) (Q j) := by
  classical
  let S := univ.filter fun R => ∃ f D, Search ρ P R f D ∧ History ρ P R f D
  obtain ⟨f₀,D₀,init⟩ := initial law hP
  obtain ⟨R,hR,maximal⟩ := exists_max_image S card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,_,_,init,startHistory law init⟩⟩
  obtain ⟨f,D,s,h⟩ := (mem_filter.mp hR).2
  refine ⟨R,f,D,s,h,?_⟩
  intro j Q w x new free
  by_contra inc
  by_cases assigned : x ∈ used P
  · obtain ⟨k,hx⟩ := mem_used.mp assigned
    have more := maximal (insert x R) (mem_filter.mpr
      ⟨mem_univ _,_,_,s.step law hP hx new w free inc,nextHistory h law hP hx new w free inc⟩)
    rw [card_insert_of_notMem new] at more
    omega
  · have more := opt _ (w.good.put law free inc)
    rw [used_put,w.cover,card_insert_of_notMem assigned] at more
    omega

variable {μ : Finset (Occ m r) → ℕ}

/-- If a row fails to be spanned, a reached element from that row
either started or ended at the offending column, unless the unreached
part has at least two members. -/
theorem many (width : 3*r ≤ m+3)
    (hP : Good (fun _ => μ) P) (s : Search (fun _ => μ) P R f D)
    (stop : ∀ j Q, Witness (fun _ => μ) P R f D j Q →
      ∀ x ∉ R, x.1 ∉ (Q j).image Prod.fst → x ∈ cl μ (Q j))
    (i : Fin m) (U : Finset (Occ m r)) (hu : U = row r i \ R) (pos : 0 < U.card) :
    r-1 ≤ (univ.filter (fun j => U ⊆ cl μ (P j \ R))).card := by
  let J := univ.filter fun j => ¬ U ⊆ cl μ (P j \ R)
  have hit (j : Fin m) (hj : j ∈ J) : i ∈ (D j).image Prod.fst := by
    by_contra hn
    apply (mem_filter.mp hj).2
    intro x hx
    by_contra out
    obtain ⟨Q,w,fail⟩ := s.expose j x out
    rw [hu] at hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    apply fail (stop j Q w x b ?_)
    rw [mem_row.mp a]
    exact fun h => hn (image_mono _ w.inside h)
  have eq : (univ.filter (fun j => U ⊆ cl μ (P j \ R))).card + J.card = m := by
    simpa [J] using card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun j => U ⊆ cl μ (P j \ R))
  have lim := s.row_bound hP i J hit
  rw [← hu] at lim
  by_cases big : 2 ≤ U.card
  · omega
  have one : U.card = 1 := by omega
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have chooseDest (x : Occ m r) : ∃ k, ∀ j, x ∈ P j → j = k := by
    by_cases fresh : x ∈ used P
    · obtain ⟨k,hk⟩ := mem_used.mp fresh
      exact ⟨k,fun _ hj => hP.unique hj hk⟩
    · exact ⟨x.1,fun j hj => False.elim (fresh (mem_used.mpr ⟨j,hj⟩))⟩
  choose g hg using chooseDest
  let V := R ∩ row r i
  have sub : J ⊆ V.image g ∪ V.image f := by
    intro j hj
    obtain ⟨x,hx,eqx⟩ := mem_image.mp (hit j hj)
    have xi := mem_row.mpr eqx
    rcases s.place _ _ hx with orig|⟨hr,hf⟩
    · have hr : x ∈ R := by
        by_contra hn
        have xx : x ∈ U := hu.symm ▸ mem_sdiff.mpr ⟨xi,hn⟩
        apply (mem_filter.mp hj).2
        rw [ha] at xx ⊢
        rw [← mem_singleton.mp xx]
        exact singleton_subset_iff.mpr (cl_contains μ _ (mem_sdiff.mpr ⟨orig,hn⟩))
      exact mem_union_left _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨hr,xi⟩,(hg x j orig).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨hr,xi⟩,hf⟩)
  have count : J.card ≤ V.card + V.card := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [hu,card_sdiff,row_card] at one
  unfold V at count
  omega

section Weights
variable (μ : Finset (Occ m r) → ℕ) (F : Finset (Occ m r))

def rise (T A : Finset (Occ m r)) : ℕ := μ (T ∪ A) - μ T
def wt (A : Finset (Occ m r)) : ℝ := ((μ A - μ F : ℕ) : ℝ) / (rise μ F A : ℝ)
def cost (L A : Finset (Occ m r)) : ℝ := wt μ F A * (rise μ L A : ℝ)

variable {μ F} {A B L : Finset (Occ m r)}
theorem cost_end (law : RankLaw μ) (F A : Finset (Occ m r)) :
    cost μ F F A = ↑(μ A - μ F : ℕ) := by
  unfold cost wt
  by_cases h : rise μ F A = 0
  · have := law.mono (show A ⊆ F ∪ A from subset_union_right)
    unfold rise at h
    rw [Nat.sub_eq_zero_of_le (show μ A ≤ μ F by omega)]
    simp
  · exact div_mul_cancel₀ _ (by exact_mod_cast h)

theorem wt_nonneg (μ : Finset (Occ m r) → ℕ) (F A : Finset (Occ m r)) :
    0 ≤ wt μ F A := by unfold wt; positivity

theorem wt_le (law : RankLaw μ) (h : A ⊆ cl μ B) : wt μ F A ≤ wt μ F B := by
  by_cases pos : μ F < μ A
  · have ab := (law.mono h).trans_eq (cl_rank law B)
    have a := law.mono (show A ⊆ F ∪ A from subset_union_right)
    have b := law.mono (show B ⊆ F ∪ B from subset_union_right)
    have sub := law.sub (F ∪ A) (cl μ B)
    rw [cl_rank law] at sub
    have meet := law.mono (show A ⊆ (F ∪ A) ∩ cl μ B from subset_inter subset_union_right h)
    have join := law.mono (show F ∪ B ⊆ (F ∪ A) ∪ cl μ B from
      union_subset_union subset_union_left (cl_contains _ _))
    have pa : 0 < rise μ F A := by unfold rise; omega
    have pb : 0 < rise μ F B := by unfold rise; omega
    unfold wt
    rw [div_le_div_iff₀ (by exact_mod_cast pa) (by exact_mod_cast pb)]
    exact_mod_cast (show (μ A - μ F) * rise μ F B ≤ (μ B - μ F) * rise μ F A from by
      have eA : rise μ F A = (μ A - μ F) + (μ (F ∪ A) - μ A) := by unfold rise; omega
      have eB : rise μ F B = (μ B - μ F) + (μ (F ∪ B) - μ B) := by unfold rise; omega
      rw [eA,eB,Nat.mul_add,Nat.mul_add,Nat.mul_comm (μ A - μ F) (μ B - μ F)]
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)
  · unfold wt
    rw [Nat.sub_eq_zero_of_le (not_lt.mp pos)]
    simp only [Nat.cast_zero,zero_div]
    exact wt_nonneg _ _ _

theorem cost_step (law : RowRank m r μ) (out : x ∉ cl μ L) (A F : Finset (Occ m r)) :
    cost μ F L A = cost μ F (insert x L) A +
      if x ∈ cl μ (L ∪ A) then wt μ F A else 0 := by
  have inc (T : Finset (Occ m r)) (h : x ∉ cl μ T) : μ (insert x T) = μ T + 1 := by
    have hi := (law.mono (subset_insert x T)).lt_of_ne (Ne.symm (mt mem_cl.mpr h))
    have sub := law.sub {x} T
    rw [law.loopless, singleton_union] at sub
    omega
  have a := inc L out
  have b := law.mono (subset_union_left (s₁ := L) (s₂ := A))
  unfold cost rise
  rw [insert_union]
  split
  next h =>
    have c := law.mono (show insert x L ⊆ insert x (L ∪ A) from insert_subset_insert x subset_union_left)
    rw [mem_cl.mp h] at c ⊢
    have eq : μ (L ∪ A) - μ L = μ (L ∪ A) - μ (insert x L) + 1 := by omega
    rw [eq,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  next h =>
    rw [inc _ h, a,Nat.add_sub_add_right,add_zero]
end Weights

theorem pivot_bound (law : RowRank m r μ) (width : 3*r ≤ m+3)
    (hP : Good (fun _ => μ) P) (s : Search (fun _ => μ) P R f D)
    (stop : ∀ j Q, Witness (fun _ => μ) P R f D j Q →
      ∀ x ∉ R, x.1 ∉ (Q j).image Prod.fst → x ∈ cl μ (Q j))
    (L F : Finset (Occ m r)) (w : Witness (fun _ => μ) P R f D j Q)
    (out : x ∉ cl μ (Q j ∪ L)) :
    (∑ i : Fin m, if x ∈ cl μ (L ∪ (row r i \ R)) then wt μ F (row r i \ R) else 0) ≤
    ∑ k, if x ∈ cl μ (L ∪ (P k \ R)) then wt μ F (P k \ R) else 0 := by
  let U (i : Fin m) := row r i \ R
  let W (k : Fin m) := P k \ R
  let I := univ.filter fun i => x ∈ cl μ (L ∪ U i)
  let J := univ.filter fun k => x ∈ cl μ (L ∪ W k)
  rw [← sum_filter, ← sum_filter]
  change ∑ i ∈ I, wt μ F (U i) ≤ ∑ k ∈ J, wt μ F (W k)
  have rows : I ⊆ (Q j).image Prod.fst := by
    intro i hi
    by_contra absent
    have sub : U i ⊆ cl μ (Q j) := by
      intro y hy
      obtain ⟨e,h⟩ := mem_sdiff.mp hy
      exact stop j Q w y h (by rwa [mem_row.mp e])
    have big := cl_mono law.toRankLaw
      (show L ∪ U i ⊆ cl μ (Q j ∪ L) from union_subset
        (subset_union_right.trans (cl_contains _ _))
        (sub.trans (cl_mono law.toRankLaw subset_union_left))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact out big
  have size : I.card ≤ r-1 := by
    have a := (card_le_card rows).trans card_image_le
    have le := law.mono (show Q j ⊆ Q j ∪ L from subset_union_left)
    rw [w.good.ind j] at le
    have b := (law.mono (subset_insert x (Q j ∪ L))).lt_of_ne (Ne.symm (mt mem_cl.mpr out))
    have c := (law.mono (subset_univ (insert x (Q j ∪ L)))).trans_eq law.full
    omega
  rcases I.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty]
    exact sum_nonneg fun k _ => wt_nonneg _ _ _
  obtain ⟨i,hi,hm⟩ := exists_max_image I (fun i => wt μ F (U i)) hne
  let K := univ.filter fun k => U i ⊆ cl μ (W k)
  have sub : K ⊆ J := by
    intro k hk
    have inc : U i ⊆ cl μ (W k) := (mem_filter.mp hk).2
    have big := cl_mono law.toRankLaw
      (show L ∪ U i ⊆ cl μ (L ∪ W k) from union_subset
        (subset_union_left.trans (cl_contains _ _))
        (inc.trans (cl_mono law.toRankLaw subset_union_right))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact mem_filter.mpr ⟨mem_univ _,big⟩
  have pos : 0 < (U i).card := by
    by_contra! bad
    have h : x ∈ cl μ (L ∪ U i) := (mem_filter.mp hi).2
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero bad),union_empty] at h
    exact out (cl_mono law.toRankLaw subset_union_right h)
  have le : I.card ≤ K.card := size.trans (many width hP s stop i (U i) rfl pos)
  calc
    _ ≤ ∑ _i ∈ I, wt μ F (U i) := sum_le_sum hm
    _ ≤ ∑ _k ∈ K, wt μ F (U i) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (wt_nonneg _ _ _)
    _ ≤ ∑ k ∈ K, wt μ F (W k) := sum_le_sum fun k hk =>
      wt_le law.toRankLaw (mem_filter.mp hk).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => wt_nonneg _ _ _

theorem compareFlag (law : RowRank m r μ) (width : 3*r ≤ m+3)
    (hP : Good (fun _ => μ) P) (s : Search (fun _ => μ) P R f D)
    (hist : History (fun _ => μ) P R f D)
    (stop : ∀ j Q, Witness (fun _ => μ) P R f D j Q →
      ∀ x ∉ R, x.1 ∉ (Q j).image Prod.fst → x ∈ cl μ (Q j)) :
    (univ \ R).card ≤ (used P \ R).card := by
  classical
  let U (i : Fin m) := row r i \ R
  let W (j : Fin m) := P j \ R
  rw [← (row_part R).sum_card,← (hP.sdiff_part R).sum_card]
  change ∑ i, (U i).card ≤ ∑ j, (W j).card
  by_cases m0 : m = 0
  · subst m; simp
  have : NeZero m := ⟨m0⟩
  obtain ⟨j,_,low⟩ := exists_min_image (univ : Finset (Fin m)) (fun k => μ (W k)) univ_nonempty
  let F := W j
  let H (L : Finset (Occ m r)) := (∑ i, cost μ F L (U i)) ≤ ∑ k, cost μ F L (W k)
  have final : H F := by
    apply hist j H
    · intro T ht
      have z (A : Finset (Occ m r)) : cost μ F T A = 0 := by
        have le := (law.mono (subset_univ (T ∪ A))).trans_eq law.full
        change μ T = r at ht
        simp [cost,rise,ht,Nat.sub_eq_zero_of_le le]
      simp [H,z]
    · intro L x Q w out ih
      have no := mt (show x ∈ cl μ L → x ∈ cl μ (Q j ∪ L) from fun h =>
        cl_mono law.toRankLaw subset_union_right h) out
      unfold H at ih ⊢
      simp only [cost_step law no, sum_add_distrib]
      exact add_le_add ih (pivot_bound law width hP s stop L F w out)
  unfold H at final
  simp only [cost_end law.toRankLaw] at final
  have le : (∑ i, (μ (U i) - μ F)) ≤ ∑ k, (μ (W k) - μ F) := by exact_mod_cast final
  have indU (i : Fin m) : μ (U i) = (U i).card :=
    indepSubset law.toRankLaw ((law.rows i).trans (row_card r i).symm) sdiff_subset
  have indW (j : Fin m) : μ (W j) = (W j).card :=
    indepSubset law.toRankLaw (hP.ind j) sdiff_subset
  calc
    _ ≤ ∑ i, ((μ (U i) - μ F) + μ F) := sum_le_sum fun i _ => by rw [indU]; omega
    _ ≤ ∑ j, ((μ (W j) - μ F) + μ F) := by
      rw [sum_add_distrib, sum_add_distrib]; exact Nat.add_le_add_right le _
    _ = _ := sum_congr rfl fun k _ => by
      rw [Nat.sub_add_cancel (show μ F ≤ μ (W k) from low k (mem_univ k)),indW]

theorem flagPartition (hl : RowRank m r μ) (width : 3*r ≤ m + 3) :
    ∃ P : Board m r, Partition univ P ∧ ∀ j, (P j).card = r ∧
      Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(P j) ∧ μ (P j) = r := by
  have law : ∀ _j : Fin m, RowRank m r μ := fun _ => hl
  obtain ⟨P,hP,opt⟩ := maximum (ρ := fun _ => μ) law
  obtain ⟨R,f,D,s,hist,stop⟩ := finishHistory law hP opt
  have less := compareFlag hl width hP s hist stop
  have full : used P = univ := by
    have left := card_sdiff_add_card_eq_card (subset_univ R)
    have right := card_sdiff_add_card_eq_card s.reached
    exact eq_of_subset_of_card_le (subset_univ _) (by omega)
  have part := hP.part
  rw [full] at part
  have eq := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => hP.size law j)).mp
    (by rw [part.sum_card]; simp [Occ])
  exact ⟨P,part,fun j => ⟨eq j (mem_univ _),hP.inj j,(hP.ind j).trans (eq j (mem_univ _))⟩⟩

end RotaRectangular.Vacancy

namespace RotaRectangular
variable {m n r : ℕ} {α : Type*}

theorem flagRectangular (M : Matroid α) (π : Occ m r → α)
    (width : 3*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k))) :
    ∃ Q, Rainbow M π Q := by
  by_cases hm : 0 < m
  case neg =>
    have : IsEmpty (Fin m) := ⟨fun i => hm (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    refine ⟨fun _ => ∅, ?_, fun j => isEmptyElim j⟩
    constructor <;> simp [Occ]
  obtain ⟨Q,part,cols⟩ := Vacancy.flagPartition (rankOfRows M π hm rank rows) width
  refine ⟨Q,part,fun j => ?_⟩
  obtain ⟨size,inj,ind⟩ := cols j
  have hr : M.eRk (π '' (Q j : Set (Occ m r))) = (Q j).card := by
    rw [← occRank_cast,ind,size]
  have same : (π '' (Q j : Set (Occ m r))).encard = (Q j : Set (Occ m r)).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact M.eRk_le_encard _
  have hfin := (Q j).finite_toSet.image (π)
  have hind : M.Indep (π '' (Q j : Set (Occ m r))) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨size,inj,(Q j).finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,size])⟩

theorem flagBases (M : Matroid α) (B : Fin m → Finset α)
    (width : 3*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Occ m r → α, (∀ i, Function.Injective (fun k => π (i,k)) ∧
      Set.range (fun k => π (i,k)) = ↑(B i)) ∧ ∃ Q, Rainbow M π Q := by
  have card (i : Fin m) : (B i).card = r := by
    have e := (rows i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  obtain ⟨π,enum⟩ := enumerateRows B card
  refine ⟨π,fun i => ⟨?_,enum i⟩,flagRectangular M π width rank ?_⟩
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
theorem flagCommonCore (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i : Set α))
    (common : ∀ i, K ⊆ B i) (large : 2*n ≤ 3*K.card + 3) : Grid M B := by
  have size (i : Fin n) : (B i).card = n := by
    have e := (base i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  by_cases hn : 0 < n
  · have le := card_le_card (common ⟨0,hn⟩)
    rw [size] at le
    have w : 3 * (n - K.card) ≤ n + 3 := by omega
    exact coreOfRainbow M B K base size common (Nat.sub_add_cancel le)
      (fun _ N π rank rows => flagRectangular N π w rank rows)
  have : IsEmpty (Fin n) := ⟨fun i => hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,fun j => isEmptyElim j⟩

end RotaRectangular
