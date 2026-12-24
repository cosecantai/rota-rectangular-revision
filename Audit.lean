import RotaRectangular

-- Regression checks spell out both claims without project-specific predicates.
example {α : Type*} {m r : ℕ} (M : Matroid α) (B : Fin m → Finset α)
    (hr : 0 < r) (width : 36*r ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Fin m × Fin r → α,
      (∀ i, Function.Injective (fun k => π (i,k)) ∧
        Set.range (fun k => π (i,k)) = (B i : Set α)) ∧
      ∃ Q : Fin m → Finset (Fin m × Fin r),
        (∀ e : Fin m × Fin r, ∃! j, e ∈ Q j) ∧
        ∀ j, (Q j).card = r ∧
          Set.InjOn (Prod.fst : Fin m × Fin r → Fin m) ↑(Q j) ∧
          Set.InjOn π ↑(Q j) ∧ M.IsBase (π '' (Q j : Set (Fin m × Fin r))) := by
  obtain ⟨π,enum,Q,h,cols⟩ := RotaRectangular.rectangularBases M B hr width rank rows
  exact ⟨π,enum,Q,fun e => h.2 e (Finset.mem_univ _),cols⟩

example {α : Type*} {n : ℕ} (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i : Set α))
    (common : ∀ i, K ⊆ B i) (large : 35*n ≤ 36*K.card) :
    ∃ g : Fin n → Fin n → α,
      (∀ i, Function.Injective (g i) ∧ Set.range (g i) = (B i : Set α)) ∧
      ∀ j, Function.Injective (fun i => g i j) ∧ M.IsBase (Set.range fun i => g i j) :=
  RotaRectangular.commonCore M B K rank base common large

-- Vacancy proof at the smaller width, also for varying matroids.
example {α : Type*} {m r : ℕ} (M : Matroid α) (B : Fin m → Finset α)
    (width : 4*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Fin m × Fin r → α,
      (∀ i, Function.Injective (fun k => π (i,k)) ∧
        Set.range (fun k => π (i,k)) = (B i : Set α)) ∧
      ∃ Q : Fin m → Finset (Fin m × Fin r),
        (∀ e : Fin m × Fin r, ∃! j, e ∈ Q j) ∧
        ∀ j, (Q j).card = r ∧
          Set.InjOn (Prod.fst : Fin m × Fin r → Fin m) ↑(Q j) ∧
          Set.InjOn π ↑(Q j) ∧ M.IsBase (π '' (Q j : Set (Fin m × Fin r))) := by
  obtain ⟨π,enum,Q,h,cols⟩ := RotaRectangular.vacancyBases M B width rank rows
  exact ⟨π,enum,Q,fun e => h.2 e (Finset.mem_univ _),cols⟩

example {α : Type*} {n : ℕ} (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i : Set α))
    (common : ∀ i, K ⊆ B i) (large : 3*n ≤ 4*K.card + 3) :
    ∃ g : Fin n → Fin n → α,
      (∀ i, Function.Injective (g i) ∧ Set.range (g i) = (B i : Set α)) ∧
      ∀ j, Function.Injective (fun i => g i j) ∧ M.IsBase (Set.range fun i => g i j) :=
  RotaRectangular.vacancyCommonCore M B K rank base common large

example {α : Type*} {m r : ℕ} (M : Fin m → Matroid α) (π : Fin m → Fin m × Fin r → α)
    (width : 4*r ≤ m + 3) (rank : ∀ j, (M j).eRank = r)
    (rows : ∀ j i, (M j).IsBase (Set.range fun k => π j (i,k))) :
    ∃ Q : Fin m → Finset (Fin m × Fin r),
      (∀ e : Fin m × Fin r, ∃! j, e ∈ Q j) ∧
      ∀ j, (Q j).card = r ∧
        Set.InjOn (Prod.fst : Fin m × Fin r → Fin m) ↑(Q j) ∧
        Set.InjOn (π j) ↑(Q j) ∧ (M j).IsBase (π j '' (Q j : Set (Fin m × Fin r))) := by
  obtain ⟨Q,h,cols⟩ := RotaRectangular.vacancyColumns M π width rank rows
  exact ⟨Q,fun e => h.2 e (Finset.mem_univ _),cols⟩

#check RotaRectangular.vacancyColumns
#check RotaRectangular.vacancyBases
#check RotaRectangular.vacancyCommonCore

-- Inspect the public goals and their definitions.
#check RotaRectangular.rectangularBases
#check RotaRectangular.commonCore
#print RotaAllocation.Partition
#print RotaRectangular.Rainbow
#print RotaRectangular.Grid

-- Allocation.lean
#print axioms RotaAllocation.Partition.sum_card
#print axioms RotaAllocation.select
#print axioms RotaAllocation.occRank_cast
#print axioms RotaAllocation.occRank_law
#print axioms RotaAllocation.selectBases

-- Averages.lean
#print axioms RotaRectangular.avg_nn
#print axioms RotaRectangular.avg_ct
#print axioms RotaRectangular.avg_sum
#print axioms RotaRectangular.avg_value
#print axioms RotaRectangular.support_hit
#print axioms RotaRectangular.strictDeficit

-- Budget.lean
#print axioms RotaRectangular.Scales.form_of_level
#print axioms RotaRectangular.Scales.eliminate_scale
#print axioms RotaRectangular.Scales.Form.eval
#print axioms RotaRectangular.Scales.score_mem
#print axioms RotaRectangular.Scales.charge_sum
#print axioms RotaRectangular.Scales.oneBudget
#print axioms RotaRectangular.makeScores

-- Compression.lean
#print axioms RotaRectangular.Charge.jump
#print axioms RotaRectangular.Charge.represent
#print axioms RotaRectangular.Charge.count
#print axioms RotaRectangular.Charge.sum_lengths
#print axioms RotaRectangular.Charge.budget
#print axioms RotaRectangular.compression

-- Core.lean
#print axioms RotaRectangular.enumerateRows
#print axioms RotaRectangular.coreOfRainbow
#print axioms RotaRectangular.coreOfScores

-- Estimates.lean
#print axioms RotaRectangular.shortfall_nn
#print axioms RotaRectangular.totals
#print axioms RotaRectangular.totalCost
#print axioms RotaRectangular.centerBound

-- Greedy.lean
#print axioms RotaRectangular.indepSubset
#print axioms RotaRectangular.greedyCuts

-- Lovasz.lean
#print axioms RotaRectangular.countIntegral
#print axioms RotaRectangular.overlap_integral
#print axioms RotaRectangular.value_attained
#print axioms RotaRectangular.value_integrable
#print axioms RotaRectangular.dist_eq
#print axioms RotaRectangular.value_cap
#print axioms RotaRectangular.value_of_indep
#print axioms RotaRectangular.value_close
#print axioms RotaRectangular.centerIntegrated
#print axioms RotaRectangular.reverseGap

-- Main.lean
#print axioms RotaRectangular.chargeInjection
#print axioms RotaRectangular.totalCharge
#print axioms RotaRectangular.noTotalTie
#print axioms RotaRectangular.uniqueWinner
#print axioms RotaRectangular.permissionRank
#print axioms RotaRectangular.regularMatching
#print axioms RotaRectangular.completeCommonCells

-- Parameters.lean
#print axioms RotaRectangular.independentReals
#print axioms RotaRectangular.parameterCount

-- Partition.lean
#print axioms RotaRectangular.rankOfRows
#print axioms RotaRectangular.rectangularOfScores

-- Peak.lean
#print axioms RotaRectangular.peakBound

-- Profiles.lean
#print axioms RotaRectangular.mem_cl
#print axioms RotaRectangular.cl_contains
#print axioms RotaRectangular.cl_mono
#print axioms RotaRectangular.cl_rank
#print axioms RotaRectangular.cl_idem
#print axioms RotaRectangular.cl_empty
#print axioms RotaRectangular.mem_cut
#print axioms RotaRectangular.mem_above
#print axioms RotaRectangular.mem_levels
#print axioms RotaRectangular.cut_anti
#print axioms RotaRectangular.above_eq_cut
#print axioms RotaRectangular.above_flat
#print axioms RotaRectangular.card_levels
#print axioms RotaRectangular.lift_nonneg
#print axioms RotaRectangular.lift_cut
#print axioms RotaRectangular.lift_le
#print axioms RotaRectangular.lift_continuous
#print axioms RotaRectangular.close_cut
#print axioms RotaRectangular.close_flat
#print axioms RotaRectangular.close_continuous
#print axioms RotaRectangular.close_ge
#print axioms RotaRectangular.close_id
#print axioms RotaRectangular.compress_lipschitz
#print axioms RotaRectangular.compress_close
#print axioms RotaRectangular.compress_continuous
#print axioms RotaRectangular.largest_exists
#print axioms RotaRectangular.center_spec
#print axioms RotaRectangular.chooseCenter_mono
#print axioms RotaRectangular.chooseCenter_closed
#print axioms RotaRectangular.chooseCenter_empty
#print axioms RotaRectangular.center_cut
#print axioms RotaRectangular.center_flat
#print axioms RotaRectangular.center_continuous
#print axioms RotaRectangular.centerOptimal

-- Rows.lean
#print axioms RotaRectangular.gapSpec
#print axioms RotaRectangular.mask_sum
#print axioms RotaRectangular.mask_overlap
#print axioms RotaRectangular.mask_nn
#print axioms RotaRectangular.row_subset
#print axioms RotaRectangular.rowCuts
#print axioms RotaRectangular.row_eq
#print axioms RotaRectangular.directGap
#print axioms RotaRectangular.rowDiscrepancy
#print axioms RotaRectangular.colDiscrepancy

-- Scales.lean
#print axioms RotaRectangular.Scales.root
#print axioms RotaRectangular.Scales.gap_cont
#print axioms RotaRectangular.Scales.gap_lip
#print axioms RotaRectangular.Scales.gap_zero
#print axioms RotaRectangular.Scales.scales
#print axioms RotaRectangular.Scales.score_cont
#print axioms RotaRectangular.Scales.score_sound

-- Scores.lean
#print axioms RotaRectangular.strictWinner
#print axioms RotaRectangular.winningHits

-- Simplex.lean
#print axioms RotaRectangular.Subdivision.coord_le_one
#print axioms RotaRectangular.Subdivision.compact_simplex
#print axioms RotaRectangular.Subdivision.vertex_injective
#print axioms RotaRectangular.Subdivision.midpoint_apply
#print axioms RotaRectangular.Subdivision.midpoint_face
#print axioms RotaRectangular.Subdivision.dist_mean_le
#print axioms RotaRectangular.Subdivision.mean_ball
#print axioms RotaRectangular.Subdivision.ratio_nonneg
#print axioms RotaRectangular.Subdivision.ratio_lt_one
#print axioms RotaRectangular.Subdivision.shrink_vertex
#print axioms RotaRectangular.Subdivision.shrink
#print axioms RotaRectangular.Subdivision.witness
#print axioms RotaRectangular.Subdivision.small_rainbow
#print axioms RotaRectangular.simplexOpen
#print axioms RotaRectangular.simultaneousHits

-- Steps.lean
#print axioms RotaRectangular.measurable_cut
#print axioms RotaRectangular.integrable_cut
#print axioms RotaRectangular.integrable_inter
#print axioms RotaRectangular.integrable_discrepancy
#print axioms RotaRectangular.integral_step
#print axioms RotaRectangular.integrable_step

-- Subdivision.lean
#print axioms RotaRectangular.Subdivision.boundary_boundary
#print axioms RotaRectangular.Subdivision.cone_boundary
#print axioms RotaRectangular.Subdivision.subdivide_add
#print axioms RotaRectangular.Subdivision.subdivide_boundary
#print axioms RotaRectangular.Subdivision.repeatSub_boundary
#print axioms RotaRectangular.Subdivision.Child.card
#print axioms RotaRectangular.Subdivision.distinguish
#print axioms RotaRectangular.Subdivision.repeatSub_zero
#print axioms RotaRectangular.Subdivision.repeatSub_congr
#print axioms RotaRectangular.Subdivision.rainbow_boundary
#print axioms RotaRectangular.Subdivision.Child.forall_mem
#print axioms RotaRectangular.Subdivision.parity

-- Theorem.lean
#print axioms RotaRectangular.analytic
#print axioms RotaRectangular.rectangular
#print axioms RotaRectangular.rectangularBases
#print axioms RotaRectangular.commonCore

-- Vacancy.lean
#print axioms RotaRectangular.Vacancy.mem_used
#print axioms RotaRectangular.Vacancy.Good.part
#print axioms RotaRectangular.Vacancy.Good.size
#print axioms RotaRectangular.Vacancy.maximum
#print axioms RotaRectangular.Vacancy.put_self
#print axioms RotaRectangular.Vacancy.put_other
#print axioms RotaRectangular.Vacancy.mem_put
#print axioms RotaRectangular.Vacancy.used_put
#print axioms RotaRectangular.Vacancy.Good.put
#print axioms RotaRectangular.Vacancy.exposed
#print axioms RotaRectangular.Vacancy.initial
#print axioms RotaRectangular.Vacancy.Located.extend
#print axioms RotaRectangular.Vacancy.grow_self
#print axioms RotaRectangular.Vacancy.grow_other
#print axioms RotaRectangular.Vacancy.grow_sub
#print axioms RotaRectangular.Vacancy.residual
#print axioms RotaRectangular.Vacancy.Good.unchanged
#print axioms RotaRectangular.Vacancy.Witness.persist
#print axioms RotaRectangular.Vacancy.Witness.transfer
#print axioms RotaRectangular.Vacancy.Search.step
#print axioms RotaRectangular.Vacancy.terminal
#print axioms RotaRectangular.Vacancy.mem_row
#print axioms RotaRectangular.Vacancy.row_card
#print axioms RotaRectangular.Vacancy.row_part
#print axioms RotaRectangular.Vacancy.Good.sdiff_part
#print axioms RotaRectangular.Vacancy.conflict
#print axioms RotaRectangular.Vacancy.Search.row_bound
#print axioms RotaRectangular.Vacancy.Search.col_bound
#print axioms RotaRectangular.Vacancy.layers
#print axioms RotaRectangular.Vacancy.compare
#print axioms RotaRectangular.Vacancy.partition

-- VacancyTheorem.lean
#print axioms RotaRectangular.vacancyColumns
#print axioms RotaRectangular.vacancyRectangular
#print axioms RotaRectangular.vacancyBases
#print axioms RotaRectangular.vacancyCommonCore

-- Flag.lean
example {α : Type*} {m r : ℕ} (M : Matroid α) (B : Fin m → Finset α)
    (width : 3*r ≤ m + 3) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Fin m × Fin r → α,
      (∀ i, Function.Injective (fun k => π (i,k)) ∧
        Set.range (fun k => π (i,k)) = (B i : Set α)) ∧
      ∃ Q : Fin m → Finset (Fin m × Fin r),
        (∀ e : Fin m × Fin r, ∃! j, e ∈ Q j) ∧
        ∀ j, (Q j).card = r ∧
          Set.InjOn (Prod.fst : Fin m × Fin r → Fin m) ↑(Q j) ∧
          Set.InjOn π ↑(Q j) ∧ M.IsBase (π '' (Q j : Set (Fin m × Fin r))) := by
  obtain ⟨π,enum,Q,h,cols⟩ := RotaRectangular.flagBases M B width rank rows
  exact ⟨π,enum,Q,fun e => h.2 e (Finset.mem_univ _),cols⟩

example {α : Type*} {n : ℕ} (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i : Set α))
    (common : ∀ i, K ⊆ B i) (large : 2*n ≤ 3*K.card + 3) :
    ∃ g : Fin n → Fin n → α,
      (∀ i, Function.Injective (g i) ∧ Set.range (g i) = (B i : Set α)) ∧
      ∀ j, Function.Injective (fun i => g i j) ∧ M.IsBase (Set.range fun i => g i j) :=
  RotaRectangular.flagCommonCore M B K rank base common large

#print axioms RotaRectangular.Vacancy.startHistory
#print axioms RotaRectangular.Vacancy.nextHistory
#print axioms RotaRectangular.Vacancy.finishHistory
#print axioms RotaRectangular.Vacancy.many
#print axioms RotaRectangular.Vacancy.cost_end
#print axioms RotaRectangular.Vacancy.wt_nonneg
#print axioms RotaRectangular.Vacancy.wt_le
#print axioms RotaRectangular.Vacancy.cost_step
#print axioms RotaRectangular.Vacancy.pivot_bound
#print axioms RotaRectangular.Vacancy.compareFlag
#print axioms RotaRectangular.Vacancy.flagPartition
#print axioms RotaRectangular.flagRectangular
#print axioms RotaRectangular.flagBases
#print axioms RotaRectangular.flagCommonCore

#check RotaRectangular.separateBases
#print axioms RotaRectangular.separateBases
