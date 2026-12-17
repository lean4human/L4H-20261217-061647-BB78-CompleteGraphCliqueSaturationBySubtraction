import Target
import Mathlib

noncomputable def Ehm.w (a b : ℕ) : ℚ := 1 / ((a + b).choose a : ℚ)

theorem Ehm.w_step (a c : ℕ) :
    ((c + 1 : ℕ) : ℚ) * Ehm.w a c = ((a + (c + 1) : ℕ) : ℚ) * Ehm.w a (c + 1) := by
  have h := Nat.choose_mul_succ_eq (a + c) a
  have h1 : a + c + 1 - a = c + 1 := by omega
  rw [h1] at h
  have p : ((a + c).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have q : ((a + (c + 1)).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : ((a + c).choose a : ℚ) * ((a + (c + 1) : ℕ) : ℚ)
      = ((a + (c + 1)).choose a : ℚ) * ((c + 1 : ℕ) : ℚ) := by exact_mod_cast h
  unfold Ehm.w
  field_simp
  linarith

theorem Ehm.point {α : Type} [DecidableEq α] (X A B : Finset α) (hA : A ⊆ X) (hB : B ⊆ X)
    (hd : Disjoint A B) (hne : B.Nonempty) :
    ∑ x ∈ X.filter (fun x => x ∉ A), Ehm.w A.card (B.erase x).card
      = (X.card : ℚ) * Ehm.w A.card B.card := by
  obtain ⟨c, hc⟩ : ∃ c, B.card = c + 1 := ⟨B.card - 1, by have := hne.card_pos; omega⟩
  have hBs : B ⊆ X.filter (fun x => x ∉ A) := fun x hx =>
    Finset.mem_filter.mpr ⟨hB hx, fun hxA => Finset.disjoint_left.mp hd hxA hx⟩
  have hcard : (X.filter (fun x => x ∉ A)).card + A.card = X.card := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_add_card_eq_card hA]
  rw [← Finset.sum_sdiff hBs]
  have e1 : ∑ x ∈ B, Ehm.w A.card (B.erase x).card = ((c + 1 : ℕ) : ℚ) * Ehm.w A.card c := by
    rw [Finset.sum_congr rfl (g := fun _ => Ehm.w A.card c), Finset.sum_const, hc, nsmul_eq_mul]
    intro x hx
    rw [Finset.card_erase_of_mem hx, hc]
    rfl
  have e2 : ∑ x ∈ X.filter (fun x => x ∉ A) \ B, Ehm.w A.card (B.erase x).card
      = (((X.filter (fun x => x ∉ A)) \ B).card : ℚ) * Ehm.w A.card B.card := by
    rw [Finset.sum_congr rfl (g := fun _ => Ehm.w A.card B.card), Finset.sum_const, nsmul_eq_mul]
    intro x hx
    rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hx).2]
  have e3 := Finset.card_sdiff_add_card_eq_card hBs
  rw [e1, e2, Ehm.w_step, hc, ← add_mul]
  congr 1
  rw [hc] at e3
  have : ((X.filter (fun x => x ∉ A)) \ B).card + (A.card + (c + 1)) = X.card := by omega
  exact_mod_cast this

/-- The set-pair inequality of Bollobás. -/
theorem Ehm.setPairs {α ι : Type} [DecidableEq α] [DecidableEq ι] (N : ℕ) :
    ∀ (X : Finset α) (I : Finset ι) (A B : ι → Finset α), X.card = N →
      (∀ i ∈ I, A i ⊆ X ∧ B i ⊆ X ∧ Disjoint (A i) (B i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) →
      ∑ i ∈ I, Ehm.w (A i).card (B i).card ≤ 1 := by
  induction N with
  | zero =>
    intro X I A B hX h1 h2
    obtain rfl : X = ∅ := Finset.card_eq_zero.mp hX
    have one : ∀ i ∈ I, ∀ j ∈ I, i = j := by
      intro i hi j hj
      by_contra hij
      apply h2 i hi j hj hij
      rw [Finset.subset_empty.mp (h1 i hi).1]
      exact Finset.disjoint_empty_left _
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have : I = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => one j hj i hi⟩
      rw [this, Finset.sum_singleton, Finset.subset_empty.mp (h1 i hi).1]
      simp [Ehm.w]
  | succ N ih =>
    intro X I A B hX h1 h2
    by_cases hE : ∃ i ∈ I, B i = ∅
    · obtain ⟨i, hi, hBi⟩ := hE
      have : I = {i} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
        by_contra hji
        apply h2 j hj i hi hji
        rw [hBi]
        exact Finset.disjoint_empty_right _
      rw [this, Finset.sum_singleton, hBi]
      simp [Ehm.w]
    · have key : ∀ x ∈ X, ∑ i ∈ I.filter (fun i => x ∉ A i),
          Ehm.w (A i).card ((B i).erase x).card ≤ 1 := by
        intro x hx
        apply ih (X.erase x) (I.filter (fun i => x ∉ A i)) A (fun i => (B i).erase x)
        · rw [Finset.card_erase_of_mem hx, hX]
          rfl
        · intro i hi
          obtain ⟨hi, hxi⟩ := Finset.mem_filter.mp hi
          obtain ⟨a, b, c⟩ := h1 i hi
          exact ⟨Finset.subset_erase.mpr ⟨a, hxi⟩, Finset.erase_subset_erase x b,
            c.mono_right (Finset.erase_subset _ _)⟩
        · intro i hi j hj hij hd
          obtain ⟨hi, hxi⟩ := Finset.mem_filter.mp hi
          obtain ⟨hj, _⟩ := Finset.mem_filter.mp hj
          apply h2 i hi j hj hij
          rw [Finset.disjoint_left] at hd ⊢
          intro y hyA hyB
          exact hd hyA (Finset.mem_erase.mpr ⟨fun e => hxi (e ▸ hyA), hyB⟩)
      have total := Finset.sum_le_sum key
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at total
      have swap : ∑ x ∈ X, ∑ i ∈ I.filter (fun i => x ∉ A i),
            Ehm.w (A i).card ((B i).erase x).card
          = ∑ i ∈ I, ∑ x ∈ X.filter (fun x => x ∉ A i),
            Ehm.w (A i).card ((B i).erase x).card := by
        apply Finset.sum_comm'
        intro x i
        simp only [Finset.mem_filter]
        tauto
      have each : ∀ i ∈ I, ∑ x ∈ X.filter (fun x => x ∉ A i),
            Ehm.w (A i).card ((B i).erase x).card
          = (X.card : ℚ) * Ehm.w (A i).card (B i).card := by
        intro i hi
        obtain ⟨a, b, c⟩ := h1 i hi
        exact Ehm.point X (A i) (B i) a b c
          (Finset.nonempty_iff_ne_empty.mpr fun e => hE ⟨i, hi, e⟩)
      rw [swap, Finset.sum_congr rfl each, ← Finset.mul_sum] at total
      have pos : (0 : ℚ) < X.card := by
        rw [hX]
        positivity
      exact le_of_mul_le_mul_left (by rw [mul_one]; exact total) pos

theorem Ehm.mem_pairs {n : ℕ} (s e : Finset (Fin n)) :
    e ∈ pairs600 s ↔ e ⊆ s ∧ e.card = 2 := by
  simp [pairs600]

theorem Ehm.card_pairs {n : ℕ} (s : Finset (Fin n)) :
    (pairs600 s).card = s.card.choose 2 := by
  have : pairs600 s = Finset.powersetCard 2 s := by
    ext e
    rw [Ehm.mem_pairs, Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard]

theorem Ehm.mem_cliques {n k : ℕ} (c : Finset (Finset (Fin n))) :
    c ∈ cliques600 n k ↔ ∃ s : Finset (Fin n), s.card = k ∧ pairs600 s = c := by
  simp [cliques600]

theorem Ehm.upper (n k : ℕ) (h2 : 2 ≤ k) (hkn : k ≤ n) :
    ∃ F, sat600 (pairs600 Finset.univ) (cliques600 n k) F ∧
      F.card = n.choose 2 - (n - k + 2).choose 2 := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k - 2) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hTc : (Finset.univ \ T).card = n - k + 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
    omega
  have hsub : pairs600 (Finset.univ \ T) ⊆ pairs600 Finset.univ := by
    intro e he
    exact (Ehm.mem_pairs _ _).mpr ⟨Finset.subset_univ _, ((Ehm.mem_pairs _ _).mp he).2⟩
  refine ⟨pairs600 Finset.univ \ pairs600 (Finset.univ \ T),
    ⟨Finset.sdiff_subset, ?_, ?_⟩, ?_⟩
  · intro c hc hcF
    obtain ⟨s, hs, rfl⟩ := (Ehm.mem_cliques c).mp hc
    have h3 : 2 ≤ (s \ T).card := by
      have := Finset.le_card_sdiff T s
      omega
    obtain ⟨e, he, hec⟩ := Finset.exists_subset_card_eq h3
    have hes : e ∈ pairs600 s :=
      (Ehm.mem_pairs _ _).mpr ⟨he.trans Finset.sdiff_subset, hec⟩
    exact (Finset.mem_sdiff.mp (hcF hes)).2 ((Ehm.mem_pairs _ _).mpr
      ⟨he.trans (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl T)), hec⟩)
  · intro e he heF
    have he' : e ∈ pairs600 (Finset.univ \ T) := by
      by_contra h
      exact heF (Finset.mem_sdiff.mpr ⟨he, h⟩)
    obtain ⟨heT, hec⟩ := (Ehm.mem_pairs _ _).mp he'
    have hdis : Disjoint T e := Finset.disjoint_left.mpr fun x hx hxe =>
      (Finset.mem_sdiff.mp (heT hxe)).2 hx
    refine ⟨pairs600 (T ∪ e), (Ehm.mem_cliques _).mpr ⟨T ∪ e, ?_, rfl⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hT, hec]
      omega
    · intro g hg
      obtain ⟨hgs, hgc⟩ := (Ehm.mem_pairs _ _).mp hg
      by_cases hgT : g ∈ pairs600 (Finset.univ \ T)
      · have hge : g ⊆ e := by
          intro x hx
          rcases Finset.mem_union.mp (hgs hx) with h | h
          · exact absurd h (Finset.mem_sdiff.mp (((Ehm.mem_pairs _ _).mp hgT).1 hx)).2
          · exact h
        rw [Finset.eq_of_subset_of_card_le hge (by omega)]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨(Ehm.mem_pairs _ _).mpr ⟨Finset.subset_univ _, hgc⟩, hgT⟩)
  · rw [Finset.card_sdiff_of_subset hsub, Ehm.card_pairs, Ehm.card_pairs, hTc,
      Finset.card_univ, Fintype.card_fin]

theorem Ehm.lower (n k : ℕ) (F : Finset (Finset (Fin n)))
    (hF : sat600 (pairs600 Finset.univ) (cliques600 n k) F) :
    n.choose 2 - (n - k + 2).choose 2 ≤ F.card := by
  obtain ⟨hFE, hfree, hsat⟩ := hF
  have hex : ∀ e ∈ pairs600 Finset.univ \ F, ∃ s : Finset (Fin n),
      s.card = k ∧ e ⊆ s ∧ pairs600 s ⊆ insert e F := by
    intro e he
    obtain ⟨heE, heF⟩ := Finset.mem_sdiff.mp he
    obtain ⟨c, hc, hcs⟩ := hsat e heE heF
    obtain ⟨s, hs, rfl⟩ := (Ehm.mem_cliques c).mp hc
    refine ⟨s, hs, ?_, hcs⟩
    by_contra hes
    apply hfree _ hc
    intro g hg
    rcases Finset.mem_insert.mp (hcs hg) with rfl | h
    · exact absurd ((Ehm.mem_pairs _ _).mp hg).1 hes
    · exact h
  choose! s hs1 hs2 hs3 using hex
  have hb := Ehm.setPairs n (Finset.univ : Finset (Fin n)) (pairs600 Finset.univ \ F)
    (fun e => e) (fun e => Finset.univ \ s e) (by rw [Finset.card_univ, Fintype.card_fin])
    (fun e he => ⟨Finset.subset_univ _, Finset.subset_univ _,
      Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 (hs2 e he hx)⟩)
    (by
      intro e he g hg heg hd
      obtain ⟨heE, heF⟩ := Finset.mem_sdiff.mp he
      have hes : e ⊆ s g := by
        intro x hx
        by_contra hxs
        exact Finset.disjoint_left.mp hd hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxs⟩)
      rcases Finset.mem_insert.mp (hs3 g hg ((Ehm.mem_pairs _ _).mpr
        ⟨hes, ((Ehm.mem_pairs _ _).mp heE).2⟩)) with h | h
      · exact heg h
      · exact heF h)
  have hw : ∀ e ∈ pairs600 Finset.univ \ F,
      Ehm.w e.card (Finset.univ \ s e).card = Ehm.w 2 (n - k) := by
    intro e he
    rw [((Ehm.mem_pairs _ _).mp (Finset.mem_sdiff.mp he).1).2,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hs1 e he]
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul] at hb
  have pos : (0 : ℚ) < ((2 + (n - k)).choose 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold Ehm.w at hb
  rw [mul_one_div, div_le_one pos] at hb
  have hb' : (pairs600 Finset.univ \ F).card ≤ (2 + (n - k)).choose 2 := by exact_mod_cast hb
  rw [add_comm 2] at hb'
  have hc := Finset.card_sdiff_add_card_eq_card hFE
  rw [Ehm.card_pairs, Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n k h2 hkn
  exact ⟨Ehm.upper n k h2 hkn, Ehm.lower n k⟩
