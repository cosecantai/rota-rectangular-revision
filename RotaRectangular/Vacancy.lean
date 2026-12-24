module

public import RotaRectangular.Greedy
public import RotaRectangular.Partition

/-!
# Moving vacancies in a partial rainbow assignment

At every column we retain enough actual partial assignments to detect
every element outside the span of the original unreached tokens. A single
global choice of destination for each reached occurrence bounds the rows
that obstruct these moves. The argument allows a separate rank per column.
-/

@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular.Vacancy

variable {m r : ℕ}

abbrev Board (m r : ℕ) := Fin m → Finset (Occ m r)
abbrev Ranks (m r : ℕ) := Fin m → Finset (Occ m r) → ℕ

variable {ρ : Ranks m r} {P Q : Board m r} {j k : Fin m} {x : Occ m r}

def used (P : Board m r) := univ.biUnion P

@[simp] theorem mem_used : x ∈ used P ↔ ∃ j, x ∈ P j := by
  simp [used]

structure Good (ρ : Ranks m r) (Q : Board m r) : Prop where
  ind : ∀ j, ρ j (Q j) = (Q j).card
  inj : ∀ j, Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(Q j)
  unique : ∀ {x j k}, x ∈ Q j → x ∈ Q k → j = k

theorem Good.part (h : Good ρ Q) : Partition (used Q) Q := by
  refine ⟨fun j e he => mem_used.mpr ⟨j,he⟩,fun e he => ?_⟩
  obtain ⟨j,hj⟩ := mem_used.mp he
  exact ⟨j,hj,fun k hk => h.unique hk hj⟩

theorem Good.size (h : Good ρ Q) (law : ∀ j, RowRank m r (ρ j)) (j : Fin m) :
    (Q j).card ≤ r := by
  rw [← h.ind, ← (law j).full]
  exact (law j).mono (subset_univ _)

theorem maximum (law : ∀ j, RowRank m r (ρ j)) :
    ∃ P, Good ρ P ∧ ∀ Q, Good ρ Q → (used Q).card ≤ (used P).card := by
  classical
  let S := univ.filter (Good ρ)
  have empty : Good ρ (fun _ => ∅) :=
    ⟨fun j => Nat.eq_zero_of_le_zero ((law j).bound _), by simp, by simp⟩
  obtain ⟨P,hP,opt⟩ := exists_max_image S (fun Q => (used Q).card)
    ⟨_,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  exact ⟨P,(mem_filter.mp hP).2,fun Q hQ => opt Q (mem_filter.mpr ⟨mem_univ _,hQ⟩)⟩

/-- The same operation covers inserting an unused token and moving a used one. -/
def put (Q : Board m r) (j : Fin m) (x : Occ m r) (k : Fin m) :=
  if k = j then insert x (Q k) else (Q k).erase x

@[simp] theorem put_self : put Q j x j = insert x (Q j) := by simp [put]

theorem put_other (h : k ≠ j) : put Q j x k = (Q k).erase x := by simp [put,h]

theorem mem_put {e : Occ m r} : e ∈ put Q j x k ↔
    (e = x ∧ k = j) ∨ (e ≠ x ∧ e ∈ Q k) := by
  by_cases hk : k = j
  · subst k
    by_cases he : e = x <;> simp [he]
  · simp [put_other hk,hk]

theorem used_put : used (put Q j x) = insert x (used Q) := by
  ext e
  by_cases he : e = x
  · subst e
    exact iff_of_true (mem_used.mpr ⟨j,by simp⟩) (mem_insert_self ..)
  · simp [mem_put,he]

theorem Good.put (h : Good ρ Q) (law : ∀ j, RowRank m r (ρ j))
    (free : x.1 ∉ (Q j).image Prod.fst) (inc : x ∉ cl (ρ j) (Q j)) :
    Good ρ (Vacancy.put Q j x) := by
  constructor
  · intro k
    by_cases hk : k = j
    · subst k
      have fresh := mt (@cl_contains _ _ _ (ρ j) (Q j) x) inc
      have hi := ((law j).mono (subset_insert x (Q j))).lt_of_ne
        (Ne.symm (mt mem_cl.mpr inc))
      rw [put_self,card_insert_of_notMem fresh]
      have lim := (law j).bound (insert x (Q j))
      rw [card_insert_of_notMem fresh] at lim
      have := h.ind j
      omega
    · rw [put_other hk]
      exact indepSubset (law k).toRankLaw (h.ind k) (erase_subset ..)
  · intro k
    by_cases hk : k = j
    · subst k
      rw [put_self]
      intro a ha b hb eq
      rcases mem_insert.mp ha with ea|qa <;> rcases mem_insert.mp hb with eb|qb
      · exact ea.trans eb.symm
      · subst a
        exact False.elim (free (mem_image.mpr ⟨_,qb,eq.symm⟩))
      · subst b
        exact False.elim (free (mem_image.mpr ⟨_,qa,eq⟩))
      · exact h.inj _ qa qb eq
    · rw [put_other hk]
      exact (h.inj k).mono (erase_subset ..)
  · intro e a b ha hb
    rcases mem_put.mp ha with ⟨rfl,rfl⟩|⟨ne,ha⟩
    · exact (mem_put.mp hb).elim (fun h => h.2.symm)
        (fun h => False.elim (h.1 rfl))
    · exact h.unique ha ((mem_put.mp hb).resolve_left (fun h => ne h.1)).2

section Exchange
variable {E : Type*} [DecidableEq E] [Fintype E] {μ : Finset E → ℕ}
  {W V : Finset E} {a e : E}

/-- A newly exposed direction after deleting a from the original set
is also exposed in the assignment that just moved a. -/
theorem exposed (law : RankLaw μ) (sub : W ⊆ V) (out : a ∉ cl μ V)
    (he : e ∉ cl μ W) (old : e ∈ cl μ (insert a W)) : e ∉ cl μ V := by
  intro inV
  have ha : a ∉ cl μ (insert e W) := by
    intro h
    have u := cl_mono law (insert_subset inV (sub.trans (cl_contains μ V))) h
    rw [cl_idem law] at u
    exact out u
  have hi := (law.mono (subset_insert e W)).lt_of_ne (Ne.symm (mt mem_cl.mpr he))
  have hj := (law.mono (subset_insert a (insert e W))).lt_of_ne (Ne.symm (mt mem_cl.mpr ha))
  rw [insert_comm,mem_cl.mp old] at hj
  have h := law.sub {a} W
  rw [singleton_union] at h
  have one := law.bound {a}
  rw [card_singleton] at one
  omega

end Exchange

variable {R : Finset (Occ m r)} {f : Occ m r → Fin m} {D : Board m r}

/-- Each token is still at home or has been sent to its recorded destination. -/
def Located (P : Board m r) (R : Finset (Occ m r)) (f : Occ m r → Fin m)
    (Q : Board m r) : Prop :=
  ∀ j, ∀ e ∈ Q j, e ∈ P j ∨ (e ∈ R ∧ f e = j)

/-- The current assignment at a vacancy in column j. The sets D accumulate
the contents of columns seen at their vacancies. Between visits to a column
only one extra token can have arrived there. -/
structure Witness (ρ : Ranks m r) (P : Board m r) (R : Finset (Occ m r))
    (f : Occ m r → Fin m) (D : Board m r) (j : Fin m) (Q : Board m r) : Prop where
  good : Good ρ Q
  cover : used Q = used P
  home : ∀ k, P k \ R ⊆ Q k
  place : Located P R f Q
  inside : Q j ⊆ D j
  extra : ∀ k, (P k \ R).card < r → (Q k \ D k).card ≤ 1

/-- A finite description of the assignments needed in the search.
The span of the original unreached entries in a column equals the
intersection of the spans witnessed there. -/
structure Search (ρ : Ranks m r) (P : Board m r) (R : Finset (Occ m r))
    (f : Occ m r → Fin m) (D : Board m r) : Prop where
  reached : R ⊆ used P
  place : Located P R f D
  fresh : ∀ k, (P k \ R).card = r → D k = ∅
  bound : ∀ k, (D k).card ≤ r - 1 + (r - (P k \ R).card - 1)
  expose : ∀ k e, e ∉ cl (ρ k) (P k \ R) →
    ∃ Q, Witness ρ P R f D k Q ∧ e ∉ cl (ρ k) (Q k)

theorem initial (law : ∀ j, RowRank m r (ρ j)) (h : Good ρ P) :
    ∃ f D, Search ρ P ∅ f D := by
  let D (j : Fin m) := if (P j).card < r then P j else ∅
  have sub (j : Fin m) : D j ⊆ P j := by
    unfold D
    split
    · exact Subset.rfl
    · exact empty_subset _
  refine ⟨Prod.fst,D,empty_subset _,fun j _ he => Or.inl (sub j he),?_,?_,?_⟩
  · intro j hj
    simp only [sdiff_empty] at hj
    simp [D,hj]
  · intro j
    unfold D
    split
    · omega
    · simp
  · intro j e he
    rw [sdiff_empty] at he
    have low : (P j).card < r := by
      have a := ((law j).mono (subset_insert e (P j))).lt_of_ne
        (Ne.symm (mt mem_cl.mpr he))
      exact (h.ind j).symm.trans_lt (a.trans_le
        (((law j).mono (subset_univ _)).trans_eq (law j).full))
    refine ⟨P,⟨h,rfl,by simp,fun _ _ hx => Or.inl hx,by simp [D,low],?_⟩,he⟩
    intro k hk
    rw [sdiff_empty] at hk
    simp [D,hk]

theorem Located.extend {b : Fin m} (h : Located P R f Q) (new : x ∉ R) :
    Located P (insert x R) (Function.update f x b) Q := by
  intro k e he
  rcases h k e he with home|⟨hr,hf⟩
  · exact Or.inl home
  · have ne : e ≠ x := fun eq => new (eq ▸ hr)
    exact Or.inr ⟨mem_insert_of_mem hr,by rw [Function.update_of_ne ne,hf]⟩

/-- Enlarge the record at the column just vacated. -/
def grow (D : Board m r) (j : Fin m) (V : Finset (Occ m r)) (k : Fin m) :=
  if k = j then V ∪ D k else D k

variable {V : Finset (Occ m r)} {b : Fin m}

@[simp] theorem grow_self : grow D j V j = V ∪ D j := by simp [grow]

theorem grow_other (h : k ≠ j) : grow D j V k = D k := by simp [grow,h]

theorem grow_sub : D k ⊆ grow D j V k := by
  unfold grow
  split
  · exact subset_union_right
  · exact Subset.rfl

theorem residual (A S : Finset (Occ m r)) (x : Occ m r) :
    A \ insert x S = (A \ S).erase x := by
  ext e
  simp only [mem_sdiff,mem_insert,mem_erase]
  tauto

theorem Good.unchanged (hP : Good ρ P) (hx : x ∈ P j) (hk : k ≠ j) :
    P k \ insert x R = P k \ R := by
  rw [residual,erase_eq_of_notMem]
  exact fun he => hk (hP.unique (mem_sdiff.mp he).1 hx)

theorem Witness.persist (law : ∀ j, RowRank m r (ρ j))
    (hP : Good ρ P) (hx : x ∈ P j) (new : x ∉ R) (sub : P j \ insert x R ⊆ V)
    (w : Witness ρ P R f D k Q) :
    Witness ρ P (insert x R) (Function.update f x b) (grow D j V) k Q := by
  refine ⟨w.good,w.cover,fun l => ?_,w.place.extend new,w.inside.trans grow_sub,?_⟩
  · rw [residual]
    exact (erase_subset ..).trans (w.home l)
  intro l hl
  by_cases old : (P l \ R).card < r
  · refine le_trans (card_le_card ?_) (w.extra l old)
    exact fun _ he => mem_sdiff.mpr
      ⟨(mem_sdiff.mp he).1,fun h => (mem_sdiff.mp he).2 (grow_sub h)⟩
  have eq : l = j := by
    by_contra h
    rw [hP.unchanged hx h] at hl
    exact old hl
  subst l
  have inc : (P j \ R).erase x ⊆ grow D j V j ∩ Q j := by
    rw [grow_self]
    rw [residual] at sub
    exact subset_inter (sub.trans subset_union_left) ((erase_subset ..).trans (w.home j))
  have hc := card_le_card inc
  have one := card_erase_add_one (mem_sdiff.mpr ⟨hx,new⟩)
  have := w.good.size law j
  rw [card_sdiff]
  omega

theorem Witness.transfer (law : ∀ j, RowRank m r (ρ j))
    (hP : Good ρ P) (hx : x ∈ P j) (new : x ∉ R) (w : Witness ρ P R f D b Q)
    (free : x.1 ∉ (Q b).image Prod.fst) (inc : x ∉ cl (ρ b) (Q b)) :
    Witness ρ P (insert x R) (Function.update f x b) (grow D j ((Q j).erase x)) j
      (put Q b x) := by
  have atj := w.home j (mem_sdiff.mpr ⟨hx,new⟩)
  have ne : j ≠ b := by
    rintro rfl
    exact free (mem_image.mpr ⟨_,atj,rfl⟩)
  have sub : P j \ insert x R ⊆ (Q j).erase x := by
    rw [residual]
    exact erase_subset_erase x (w.home j)
  have old := w.persist (b := b) law hP hx new sub
  refine ⟨w.good.put law free inc,?_,?_,?_,?_,?_⟩
  · rw [used_put,w.cover,insert_eq_of_mem (mem_used.mpr ⟨j,hx⟩)]
  · intro k e he
    rw [residual] at he
    exact mem_put.mpr (Or.inr ⟨(mem_erase.mp he).1,w.home k (mem_erase.mp he).2⟩)
  · intro k e he
    rcases mem_put.mp he with ⟨rfl,rfl⟩|⟨_,h⟩
    · exact Or.inr ⟨mem_insert_self ..,Function.update_self ..⟩
    · exact old.place _ _ h
  · rw [put_other ne,grow_self]
    exact subset_union_left
  · intro k hk
    by_cases kb : k = b
    · subst k
      rw [put_self]
      refine le_trans (card_le_card (t := {x}) ?_) (card_singleton _).le
      intro e he
      obtain ⟨h,hn⟩ := mem_sdiff.mp he
      exact mem_singleton.mpr ((mem_insert.mp h).resolve_right
        (fun hq => hn (old.inside hq)))
    · rw [put_other kb]
      refine le_trans (card_le_card ?_) (old.extra k hk)
      exact fun _ he => mem_sdiff.mpr
        ⟨(mem_erase.mp (mem_sdiff.mp he).1).2,(mem_sdiff.mp he).2⟩

/-- One new global label suffices. Retain every earlier witness, and
use the new partial arrangement for the directions that have just appeared. -/
theorem Search.step (s : Search ρ P R f D) (law : ∀ j, RowRank m r (ρ j))
    (hP : Good ρ P) (hx : x ∈ P j) (new : x ∉ R) (w : Witness ρ P R f D b Q)
    (free : x.1 ∉ (Q b).image Prod.fst) (inc : x ∉ cl (ρ b) (Q b)) :
    Search ρ P (insert x R) (Function.update f x b) (grow D j ((Q j).erase x)) := by
  have home := mem_sdiff.mpr ⟨hx,new⟩
  have atj := w.home j home
  have ne : j ≠ b := by
    rintro rfl
    exact free (mem_image.mpr ⟨_,atj,rfl⟩)
  have sub : P j \ insert x R ⊆ (Q j).erase x := by
    rw [residual]
    exact erase_subset_erase x (w.home j)
  have sz := w.good.size law j
  have orig := (card_le_card (w.home j)).trans sz
  have one := card_erase_add_one home
  have less := card_erase_add_one atj
  refine ⟨insert_subset (mem_used.mpr ⟨j,hx⟩) s.reached,?_,?_,?_,?_⟩
  · intro k e he
    have prev := s.place.extend (b := b) new
    by_cases hk : k = j
    · subst k
      rw [grow_self] at he
      rcases mem_union.mp he with h|h
      · exact w.place.extend new _ _ (mem_erase.mp h).2
      · exact prev _ _ h
    · rw [grow_other hk] at he
      exact prev _ _ he
  · intro k hk
    by_cases h : k = j
    · subst k
      rw [residual] at hk
      omega
    · rw [grow_other h]
      rw [hP.unchanged hx h] at hk
      exact s.fresh k hk
  · intro k
    by_cases h : k = j
    · subst k
      rw [grow_self,residual]
      by_cases old : (P j \ R).card < r
      · have adds : ((Q j).erase x \ D j).card ≤ 1 := by
          refine le_trans (card_le_card ?_) (w.extra j old)
          exact fun _ he => mem_sdiff.mpr
            ⟨(mem_erase.mp (mem_sdiff.mp he).1).2,(mem_sdiff.mp he).2⟩
        rw [← card_sdiff_add_card]
        have := s.bound j
        omega
      · rw [s.fresh j (le_antisymm orig (le_of_not_gt old)),union_empty]
        omega
    · rw [grow_other h,hP.unchanged hx h]
      exact s.bound k
  · intro k e he
    by_cases old : e ∈ cl (ρ k) (P k \ R)
    · have h : k = j := by
        by_contra u
        rw [hP.unchanged hx u] at he
        exact he old
      subst k
      refine ⟨_,w.transfer law hP hx new free inc,?_⟩
      rw [put_other ne]
      have out : x ∉ cl (ρ j) ((Q j).erase x) := by
        intro hin
        have g := mem_cl.mp hin
        rw [insert_erase atj,w.good.ind] at g
        have := (law j).bound ((Q j).erase x)
        omega
      apply exposed (law j).toRankLaw sub out he
      rw [residual,insert_erase home]
      exact old
    · obtain ⟨T,t,ht⟩ := s.expose k e old
      exact ⟨T,t.persist law hP hx new sub,ht⟩

theorem terminal (law : ∀ j, RowRank m r (ρ j))
    (hP : Good ρ P) (opt : ∀ Q, Good ρ Q → (used Q).card ≤ (used P).card) :
    ∃ R f D, Search ρ P R f D ∧ ∀ j, ∀ x ∉ R, x.1 ∉ (D j).image Prod.fst →
      x ∈ cl (ρ j) (P j \ R) := by
  classical
  let S := univ.filter fun R => ∃ f D, Search ρ P R f D
  obtain ⟨R,hR,maximal⟩ := exists_max_image S card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,initial law hP⟩⟩
  obtain ⟨f,D,s⟩ := (mem_filter.mp hR).2
  refine ⟨R,f,D,s,?_⟩
  intro j x new absent
  by_contra inc
  obtain ⟨Q,w,hi⟩ := s.expose j x inc
  have free := mt (show x.1 ∈ (Q j).image Prod.fst → x.1 ∈ (D j).image Prod.fst
    from fun h => image_mono _ w.inside h) absent
  by_cases assigned : x ∈ used P
  · obtain ⟨k,hx⟩ := mem_used.mp assigned
    have more := maximal (insert x R) (mem_filter.mpr
      ⟨mem_univ _,_,_,s.step law hP hx new w free hi⟩)
    rw [card_insert_of_notMem new] at more
    omega
  · have more := opt _ (w.good.put law free hi)
    rw [used_put,w.cover,card_insert_of_notMem assigned] at more
    omega

def row (r : ℕ) (i : Fin m) := univ.image (fun k : Fin r => (i,k))

@[simp] theorem mem_row {i : Fin m} : x ∈ row r i ↔ x.1 = i := by
  rcases x with ⟨a,c⟩
  simp [row,eq_comm]

@[simp] theorem row_card (r : ℕ) (i : Fin m) : (row r i).card = r := by
  rw [row,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

theorem row_part (R : Finset (Occ m r)) :
    Partition (univ \ R) (fun i => row r i \ R) := by
  refine ⟨fun i e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩,?_⟩
  intro e he
  exact ⟨e.1,mem_sdiff.mpr ⟨mem_row.mpr rfl,(mem_sdiff.mp he).2⟩,
    fun i hi => (mem_row.mp (mem_sdiff.mp hi).1).symm⟩

theorem Good.sdiff_part (h : Good ρ P) (R : Finset (Occ m r)) :
    Partition (used P \ R) (fun j => P j \ R) := by
  refine ⟨fun j e he => mem_sdiff.mpr
    ⟨mem_used.mpr ⟨j,(mem_sdiff.mp he).1⟩,(mem_sdiff.mp he).2⟩,?_⟩
  intro e he
  obtain ⟨j,hj⟩ := mem_used.mp (mem_sdiff.mp he).1
  exact ⟨j,mem_sdiff.mpr ⟨hj,(mem_sdiff.mp he).2⟩,
    fun k hk => h.unique (mem_sdiff.mp hk).1 hj⟩

/-- If an unreached row has more entries than an unreached column,
the row must have occurred in that column at some recorded visit. -/
theorem conflict (law : ∀ j, RowRank m r (ρ j))
    (stop : ∀ j, ∀ x ∉ R, x.1 ∉ (D j).image Prod.fst → x ∈ cl (ρ j) (P j \ R))
    (i j : Fin m) (tooMany : (P j \ R).card < (row r i \ R).card) :
    i ∈ (D j).image Prod.fst := by
  by_contra absent
  have sub : row r i \ R ⊆ cl (ρ j) (P j \ R) := by
    intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    exact stop j x hn (by rwa [mem_row.mp h])
  have full : ρ j (row r i) = (row r i).card := ((law j).rows i).trans (row_card r i).symm
  have ind := indepSubset (law j).toRankLaw full (sdiff_subset (t := R))
  have le := (law j).mono sub
  rw [ind,cl_rank (law j).toRankLaw] at le
  exact tooMany.not_ge (le.trans ((law j).bound _))

/-- Each row can block at most one original position per token, plus
one additional position per reached token. -/
theorem Search.row_bound (s : Search ρ P R f D) (h : Good ρ P) (i : Fin m)
    (J : Finset (Fin m)) (hit : ∀ j ∈ J, i ∈ (D j).image Prod.fst) :
    J.card + (row r i \ R).card ≤ 2*r := by
  have chooseDest (x : Occ m r) : ∃ k, ∀ j, x ∈ P j → j = k := by
    by_cases fresh : x ∈ used P
    · obtain ⟨k,hk⟩ := mem_used.mp fresh
      exact ⟨k,fun _ hj => h.unique hj hk⟩
    · exact ⟨x.1,fun j hj => False.elim (fresh (mem_used.mpr ⟨j,hj⟩))⟩
  choose g hg using chooseDest
  have sub : J ⊆ (row r i).image g ∪ (R ∩ row r i).image f := by
    intro j hj
    obtain ⟨x,hx,eq⟩ := mem_image.mp (hit j hj)
    rcases s.place _ _ hx with orig|⟨hr,hf⟩
    · exact mem_union_left _ (mem_image.mpr ⟨x,mem_row.mpr eq,(hg x j orig).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨hr,mem_row.mpr eq⟩,hf⟩)
  have lim := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hsmall := card_le_card (inter_subset_right (s₁ := R) (s₂ := row r i))
  rw [card_sdiff]
  rw [row_card] at lim hsmall ⊢
  omega

theorem Search.col_bound (s : Search ρ P R f D) (j : Fin m) (I : Finset (Fin m))
    (hit : ∀ i ∈ I, i ∈ (D j).image Prod.fst) : I.card ≤ r - 1 + (r - (P j \ R).card - 1) :=
  (card_le_card (show I ⊆ (D j).image Prod.fst from fun i hi => hit i hi)).trans
    (card_image_le.trans (s.bound j))

theorem layers (t : Fin m → ℕ) (lim : ∀ i, t i ≤ r) :
    (∑ i, t i) = ∑ h ∈ range r, (univ.filter (fun i => h < t i)).card := by
  have eq (i : Fin m) : t i = ∑ h ∈ range r, if h < t i then 1 else 0 := by
    rw [← card_filter]
    have f : (range r).filter (fun h => h < t i) = range (t i) := by
      ext h
      simp only [mem_filter,mem_range]
      exact and_iff_right_of_imp (fun lt => lt.trans_le (lim i))
    rw [f,card_range]
  calc
    _ = ∑ i, ∑ h ∈ range r, if h < t i then 1 else 0 := sum_congr rfl fun i _ => eq i
    _ = _ := by rw [sum_comm]; simp only [← card_filter]

/-- Compare every level of the two residual size distributions. An excess
would give a complete rectangle of conflicts whose sides are too large. -/
theorem compare (law : ∀ j, RowRank m r (ρ j)) (width : 4*r ≤ m + 3)
    (hP : Good ρ P) (s : Search ρ P R f D)
    (stop : ∀ j, ∀ x ∉ R, x.1 ∉ (D j).image Prod.fst → x ∈ cl (ρ j) (P j \ R)) :
    (univ \ R).card ≤ (used P \ R).card := by
  let t (i : Fin m) := (row r i \ R).card
  let u (j : Fin m) := (P j \ R).card
  have tr (i : Fin m) : t i ≤ r := (card_le_card sdiff_subset).trans_eq (row_card r i)
  have ur (j : Fin m) : u j ≤ r := (card_le_card sdiff_subset).trans (hP.size law j)
  rw [← (row_part R).sum_card,← (hP.sdiff_part R).sum_card,layers t tr,layers u ur]
  refine sum_le_sum fun a ha => ?_
  let I := univ.filter fun i => a < t i
  let J := univ.filter fun j => u j ≤ a
  have eq : J.card + (univ.filter fun j => a < u j).card = m := by
    simpa [J] using card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun j => u j ≤ a)
  change I.card ≤ _
  by_contra! bad
  have ip : 0 < I.card := lt_of_le_of_lt (Nat.zero_le _) bad
  have jp : 0 < J.card := by
    have l : I.card ≤ m := by simpa using card_le_univ I
    omega
  have hit (i : Fin m) (hi : i ∈ I) (j : Fin m) (hj : j ∈ J) :
      i ∈ (D j).image Prod.fst :=
    conflict law stop i j (lt_of_le_of_lt (mem_filter.mp hj).2 (mem_filter.mp hi).2)
  obtain ⟨i,hi⟩ := card_pos.mp ip
  obtain ⟨j,hj⟩ := card_pos.mp jp
  have rowLim : J.card + t i ≤ 2*r := s.row_bound hP i J (hit i hi)
  have colLim := s.col_bound j I (fun k hk => hit k hk j hj)
  have ni : a < t i := (mem_filter.mp hi).2
  have := mem_range.mp ha
  omega

/-- A rank-r matroid at each output column, with every input row a basis.
No relation between the column rank functions is needed. -/
theorem partition (law : ∀ j, RowRank m r (ρ j)) (width : 4*r ≤ m + 3) :
    ∃ P, Partition univ P ∧ ∀ j, (P j).card = r ∧
      Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(P j) ∧ ρ j (P j) = r := by
  obtain ⟨P,hP,opt⟩ := maximum law
  obtain ⟨R,f,D,s,stop⟩ := terminal law hP opt
  have less := compare law width hP s stop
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
