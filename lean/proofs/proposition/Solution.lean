import Target

private lemma row_separation {h w : ℕ} {tiles : Finset SquareTile} {a b : SquareTile}
    (tiling : SquareTiling h w tiles) (ha : a ∈ tiles) (hb : b ∈ tiles) (hne : a ≠ b)
    {y : ℝ} (hya : a.bottom ≤ y ∧ y < a.bottom + a.side)
    (hyb : b.bottom ≤ y ∧ y < b.bottom + b.side) :
    a.left + a.side ≤ b.left ∨ b.left + b.side ≤ a.left := by
  by_contra! hoverlap
  obtain ⟨has, hal, hab, haw, hah⟩ := tiling.1 a ha
  obtain ⟨hbs, hbl, hbb, hbw, hbh⟩ := tiling.1 b hb
  let x := max a.left b.left
  have haSide : (0 : ℝ) < a.side := by exact_mod_cast has
  have hbSide : (0 : ℝ) < b.side := by exact_mod_cast hbs
  have hxA : x < a.left + a.side := max_lt (by linarith) hoverlap.1
  have hxB : x < b.left + b.side := max_lt hoverlap.2 (by linarith)
  obtain ⟨c, _, hunique⟩ := tiling.2 x y
    (hal.trans (le_max_left _ _)) (hxA.trans_le haw)
    (hab.trans hya.1) (hya.2.trans_le hah)
  have hac := hunique a ⟨ha, le_max_left _ _, hxA, hya.1, hya.2⟩
  have hbc := hunique b ⟨hb, le_max_right _ _, hxB, hyb.1, hyb.2⟩
  exact hne (hac.trans hbc.symm)

private lemma integral_cover_at_nat_x {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) {y : ℝ} (hy : 0 ≤ y) (hyh : y < h)
    (n : ℕ) (hn : n < w) :
    ∃ t ∈ tiles, t.covers n y ∧ ∃ k : ℕ, t.left = k := by
  induction n with
  | zero =>
    have hw : (0 : ℝ) < w := by exact_mod_cast hn
    obtain ⟨t, ⟨ht, hc⟩, _⟩ := tiling.2 0 y le_rfl hw hy hyh
    have hz := (tiling.1 t ht).2.1
    exact ⟨t, ht, by simpa using hc, 0, by simpa using le_antisymm hc.1 hz⟩
  | succ n ih =>
    obtain ⟨a, ha, hac, k, hk⟩ := ih (by omega)
    have hcast : (n.succ : ℝ) = (n : ℝ) + 1 := Nat.cast_succ _
    have haBound : n < k + a.side := by
      have hc := hac.2.1
      rw [hk, ← Nat.cast_add] at hc
      exact_mod_cast hc
    by_cases hsame : n + 1 < k + a.side
    · have hsameR : (n.succ : ℝ) < ((k + a.side : ℕ) : ℝ) := by exact_mod_cast hsame
      refine ⟨a, ha, ⟨?_, ?_, hac.2.2⟩, k, hk⟩
      · rw [hcast]
        linarith [hac.1]
      · simpa only [hk, Nat.cast_add, Nat.cast_succ, Nat.cast_one] using hsameR
    · have haRight : a.left + a.side = (n.succ : ℝ) := by
        rw [hk, ← Nat.cast_add]
        exact_mod_cast (show k + a.side = n.succ by omega)
      have hnR : (n.succ : ℝ) < w := by exact_mod_cast hn
      obtain ⟨b, ⟨hb, hbc⟩, _⟩ := tiling.2 n.succ y (by positivity) hnR hy hyh
      have hne : a ≠ b := by
        intro he
        subst b
        exact (ne_of_lt hbc.2.1) haRight.symm
      have hab := row_separation tiling ha hb hne hac.2.2 hbc.2.2
      refine ⟨b, hb, hbc, n.succ, ?_⟩
      rcases hab with hab | hba
      · linarith [hbc.1]
      · have hc := hbc.2.1
        linarith [hac.1]

/-- Integer side lengths force integer left coordinates in an exact tiling. -/
private theorem exists_nat_left {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) (t : SquareTile) (ht : t ∈ tiles) :
    ∃ n : ℕ, t.left = n := by
  obtain ⟨hp, hx, hy, hxw, hyh⟩ := tiling.1 t ht
  have hpR : (0 : ℝ) < t.side := by exact_mod_cast hp
  have hxl : t.left < (w : ℝ) := by linarith
  have hyl : t.bottom < (h : ℝ) := by linarith
  let j := ⌊t.left⌋₊
  have hj : j < w := (Nat.floor_lt hx).2 hxl
  obtain ⟨a, ha, hac, k, hk⟩ := integral_cover_at_nat_x tiling hy hyl j hj
  have hl : (j : ℝ) ≤ t.left := Nat.floor_le hx
  have hu : t.left < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have haRight : j < k + a.side := by
    have hc := hac.2.1
    rw [hk, ← Nat.cast_add] at hc
    exact_mod_cast hc
  have hstep : (j : ℝ) + 1 ≤ ((k + a.side : ℕ) : ℝ) := by exact_mod_cast haRight
  have haCovers : a.covers t.left t.bottom := by
    refine ⟨hac.1.trans hl, ?_, hac.2.2⟩
    rw [hk, ← Nat.cast_add]
    exact hu.trans_le hstep
  obtain ⟨s, _, huniq⟩ := tiling.2 t.left t.bottom hx hxl hy hyl
  have htCovers : t.covers t.left t.bottom := ⟨le_rfl, by linarith, le_rfl, by linarith⟩
  have hat : a = t := (huniq a ⟨ha, haCovers⟩).trans (huniq t ⟨ht, htCovers⟩).symm
  exact ⟨k, hat ▸ hk⟩

private def transposeTile : SquareTile ↪ SquareTile where
  toFun t := ⟨t.bottom, t.left, t.side⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hb, hl, hs⟩ := SquareTile.mk.inj h
    exact (SquareTile.mk.injEq ..).mpr ⟨hl, hb, hs⟩

private theorem transpose_bounds {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) : SquareTiling w h (tiles.map transposeTile) := by
  have htCov (t : SquareTile) (x y : ℝ) : (transposeTile t).covers x y ↔ t.covers y x := by
    change (t.bottom ≤ x ∧ x < t.bottom + t.side ∧ t.left ≤ y ∧ y < t.left + t.side) ↔
      (t.left ≤ y ∧ y < t.left + t.side ∧ t.bottom ≤ x ∧ x < t.bottom + t.side)
    tauto
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hp, hl, hb, hw, hh⟩ := tiling.1 s hs
    exact ⟨hp, hb, hl, hh, hw⟩
  · intro x y hx hX hy hY
    obtain ⟨t, ⟨ht, hc⟩, huniq⟩ := tiling.2 y x hy hY hx hX
    refine ⟨transposeTile t, ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, (htCov t x y).2 hc⟩, ?_⟩
    rintro s ⟨hs, hsc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact congrArg transposeTile (huniq a ⟨ha, (htCov a x y).1 hsc⟩)

/-- Integer side lengths also force integer bottom coordinates. -/
private theorem exists_nat_bottom {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) (t : SquareTile) (ht : t ∈ tiles) :
    ∃ n : ℕ, t.bottom = n :=
  exists_nat_left (transpose_bounds tiling) (transposeTile t) (Finset.mem_map.mpr ⟨t, ht, rfl⟩)

private structure GridTile where
  x : ℕ
  y : ℕ
  size : ℕ
  deriving DecidableEq

private def realTile : GridTile ↪ SquareTile where
  toFun t := ⟨t.x, t.y, t.size⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hx, hy, hs⟩ := SquareTile.mk.inj h
    exact (GridTile.mk.injEq ..).mpr ⟨by exact_mod_cast hx, by exact_mod_cast hy, hs⟩

private def GridTile.covers (t : GridTile) (i j : ℕ) : Prop :=
  t.x ≤ i ∧ i < t.x + t.size ∧ t.y ≤ j ∧ j < t.y + t.size

private instance (t : GridTile) (i j : ℕ) : Decidable (t.covers i j) := by
  unfold GridTile.covers
  infer_instance

private theorem tile_of_grid {allow : ℕ → Prop} {h w : ℕ} (tiles : Finset GridTile)
    (positive : ∀ s, allow s → 0 < s)
    (hbound : ∀ t ∈ tiles, allow t.size ∧ t.x + t.size ≤ w ∧ t.y + t.size ≤ h)
    (hcover : ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j) :
    SquareTileable allow h w := by
  classical
  have cover_iff (t : GridTile) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (realTile t).covers x y ↔ t.covers ⌊x⌋₊ ⌊y⌋₊ := by
    change ((t.x : ℝ) ≤ x ∧ x < (t.x : ℝ) + t.size ∧
      (t.y : ℝ) ≤ y ∧ y < (t.y : ℝ) + t.size) ↔ t.covers ⌊x⌋₊ ⌊y⌋₊
    simp only [GridTile.covers, ← Nat.cast_add,
      Nat.le_floor_iff hx, Nat.le_floor_iff hy, Nat.floor_lt hx, Nat.floor_lt hy]
  refine ⟨tiles.map realTile, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨ha₀, hx, hy⟩ := hbound a ha
    change 0 < a.size ∧ (0 : ℝ) ≤ a.x ∧ (0 : ℝ) ≤ a.y ∧
      (a.x : ℝ) + a.size ≤ w ∧ (a.y : ℝ) + a.size ≤ h
    exact ⟨positive a.size ha₀, by positivity, by positivity,
      by exact_mod_cast hx, by exact_mod_cast hy⟩
  · intro x y hx hxw hy hyh
    let i : Fin w := ⟨⌊x⌋₊, (Nat.floor_lt hx).2 hxw⟩
    let j : Fin h := ⟨⌊y⌋₊, (Nat.floor_lt hy).2 hyh⟩
    obtain ⟨s, hsc, huniq⟩ := hcover i j
    refine ⟨realTile s, ⟨Finset.mem_map.mpr ⟨s, s.property, rfl⟩, (cover_iff s x y hx hy).2 hsc⟩, ?_⟩
    rintro t ⟨ht, htc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact congrArg (fun tile : tiles => realTile tile) (huniq ⟨a, ha⟩ ((cover_iff a x y hx hy).1 htc))
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact (hbound a ha).1

private def CertifiedGrid (allow : ℕ → Prop) (h w : ℕ) (tiles : Finset GridTile) : Prop :=
  (∀ t ∈ tiles, allow t.size ∧ t.x + t.size ≤ w ∧ t.y + t.size ≤ h) ∧
    ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j

private theorem squareTileable_iff_certifiedGrid {allow : ℕ → Prop} {h w : ℕ}
    (positive : ∀ s, allow s → 0 < s) :
    SquareTileable allow h w ↔ ∃ tiles, CertifiedGrid allow h w tiles := by
  classical
  refine ⟨?_, fun ⟨tiles, hb, hc⟩ => tile_of_grid tiles positive hb hc⟩
  rintro ⟨S, hS, hallowS⟩
  have hintegral (t : S) : ∃ a : GridTile, realTile a = t.val := by
    obtain ⟨⟨l, b, s⟩, ht⟩ := t
    obtain ⟨x, hx⟩ := exists_nat_left hS ⟨l, b, s⟩ ht
    obtain ⟨y, hy⟩ := exists_nat_bottom hS ⟨l, b, s⟩ ht
    refine ⟨⟨x, y, s⟩, ?_⟩
    exact (SquareTile.mk.injEq ..).mpr ⟨hx.symm, hy.symm, rfl⟩
  choose ofReal hofReal using hintegral
  let cells := S.attach.image ofReal
  have hmem (a : GridTile) : a ∈ cells ↔ realTile a ∈ S := by
    constructor
    · intro ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hofReal b]
      exact b.property
    · intro ha
      refine Finset.mem_image.mpr ⟨⟨realTile a, ha⟩, by simp, ?_⟩
      exact realTile.injective (hofReal _)
  have aligns (t : GridTile) (x y : ℕ) : (realTile t).covers x y ↔ t.covers x y := by
    change ((t.x : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (t.x : ℝ) + t.size ∧
      (t.y : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < (t.y : ℝ) + t.size) ↔ t.covers x y
    simp only [GridTile.covers, ← Nat.cast_add, Nat.cast_le, Nat.cast_lt]
  refine ⟨cells, ?_, ?_⟩
  · intro a ha
    have hreal := (hmem a).1 ha
    obtain ⟨_, _, _, hx, hy⟩ := hS.1 (realTile a) hreal
    change (a.x : ℝ) + a.size ≤ w at hx
    change (a.y : ℝ) + a.size ≤ h at hy
    exact ⟨hallowS (realTile a) hreal, by exact_mod_cast hx, by exact_mod_cast hy⟩
  · intro i j
    obtain ⟨a, ⟨ha, hac⟩, hu⟩ := hS.2 i.val j.val (by positivity)
      (by exact_mod_cast i.isLt) (by positivity) (by exact_mod_cast j.isLt)
    let t := ofReal ⟨a, ha⟩
    have hreal : realTile t = a := hofReal ⟨a, ha⟩
    have htc : (realTile t).covers i.val j.val := hreal.symm ▸ hac
    have ht : t ∈ cells := (hmem t).2 (hreal.symm ▸ ha)
    refine ⟨⟨t, ht⟩, (aligns t i.val j.val).1 htc, ?_⟩
    intro b hb
    apply Subtype.ext
    apply realTile.injective
    change realTile b.val = realTile t
    rw [hreal]
    exact hu (realTile b.val) ⟨(hmem b.val).1 b.property, (aligns b.val i.val j.val).2 hb⟩

private def cells (h w : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range w ×ˢ Finset.range h

private def tileCells (t : GridTile) : Finset (ℕ × ℕ) :=
  Finset.Ico t.x (t.x + t.size) ×ˢ Finset.Ico t.y (t.y + t.size)

private theorem mem_tileCells {t : GridTile} {p : ℕ × ℕ} :
    p ∈ tileCells t ↔ t.x ≤ p.1 ∧ p.1 < t.x + t.size ∧
      t.y ≤ p.2 ∧ p.2 < t.y + t.size := by
  rcases p with ⟨x, y⟩
  simp [tileCells, and_assoc]

private theorem sum_cells_as_tiles {h w : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (ht : CertifiedGrid allow h w tiles) (weight : ℕ × ℕ → ℤ) :
    ∑ q ∈ cells h w, weight q = ∑ t ∈ tiles, ∑ q ∈ tileCells t, weight q := by
  classical
  have inside {t : GridTile} (hm : t ∈ tiles) {p : ℕ × ℕ} (hp : p ∈ tileCells t) :
      p ∈ cells h w := by
    obtain ⟨_, hx, hy⟩ := ht.1 t hm
    have hp' := mem_tileCells.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hp'.2.1.trans_le hx), Finset.mem_range.mpr (hp'.2.2.2.trans_le hy)⟩
  have same : tiles.biUnion tileCells = cells h w := by
    ext p
    constructor
    · intro hp
      obtain ⟨t, ht, hp⟩ := Finset.mem_biUnion.mp hp
      exact inside ht hp
    · intro hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      obtain ⟨t, hcover, _⟩ := ht.2 ⟨p.1, Finset.mem_range.mp hx⟩ ⟨p.2, Finset.mem_range.mp hy⟩
      exact Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hcover.1, hcover.2.1⟩, Finset.mem_Ico.mpr hcover.2.2⟩⟩
  have hdis : Set.PairwiseDisjoint (↑tiles) tileCells := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    have hc := Finset.mem_product.mp (inside ha hpa)
    obtain ⟨t, _, huniq⟩ := ht.2 ⟨p.1, Finset.mem_range.mp hc.1⟩ ⟨p.2, Finset.mem_range.mp hc.2⟩
    have h_a := huniq ⟨a, ha⟩ (mem_tileCells.mp hpa)
    have h_b := huniq ⟨b, hb⟩ (mem_tileCells.mp hpb)
    exact hab (congrArg Subtype.val (h_a.trans h_b.symm))
  rw [← same, Finset.sum_biUnion hdis]

private def legal (s : ℕ) : Prop := s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 7

private def bySize (tiles : Finset GridTile) (s : ℕ) : Finset GridTile :=
  tiles.filter (fun t => t.size = s)

private theorem sum_by_size (tiles : Finset GridTile) (hsize : ∀ t ∈ tiles, legal t.size)
    (f : ℕ → ℕ) :
    (∑ t ∈ tiles, f t.size) =
      f 2 * (bySize tiles 2).card + f 3 * (bySize tiles 3).card +
      f 5 * (bySize tiles 5).card + f 7 * (bySize tiles 7).card := by
  have point (t : GridTile) (ht : t ∈ tiles) :
      f t.size = (if t.size = 2 then f 2 else 0) + (if t.size = 3 then f 3 else 0) +
        (if t.size = 5 then f 5 else 0) + (if t.size = 7 then f 7 else 0) := by
    have hs := hsize t ht
    rcases hs with h | h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl point, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [bySize, Nat.mul_comm]

private def xSupport (t : GridTile) : Finset ℕ := Finset.Ico t.x (t.x + t.size)

private def ySupport (t : GridTile) : Finset ℕ := Finset.Ico t.y (t.y + t.size)

private def vertical (tiles : Finset GridTile) (x : ℕ) : Finset GridTile :=
  tiles.filter (fun t => x ∈ xSupport t)

private def odds (tiles : Finset GridTile) : Finset GridTile :=
  tiles.filter (fun t => t.size ≠ 2)

private theorem y_section {n x : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles)
    (hx : x < n) : (∑ t ∈ vertical tiles x, t.size) = 7 := by
  have unionEq : (vertical tiles x).biUnion ySupport = Finset.range 7 := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, hm, hyt⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hyt).2.trans_le
        (ht.1 t (Finset.mem_filter.mp hm).1).2.2)
    · intro hy
      obtain ⟨t, hc, _⟩ := ht.2 ⟨x, hx⟩ ⟨y, Finset.mem_range.mp hy⟩
      exact Finset.mem_biUnion.mpr ⟨t.val,
        Finset.mem_filter.mpr ⟨t.property, Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩⟩,
        Finset.mem_Ico.mpr hc.2.2⟩
  have hd : Set.PairwiseDisjoint (↑(vertical tiles x)) ySupport := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr fun y hay hby => ?_
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp (show a ∈ vertical tiles x from ha)
    obtain ⟨hb, hbx⟩ := Finset.mem_filter.mp (show b ∈ vertical tiles x from hb)
    have hy : y < 7 := ((Finset.mem_Ico.mp hay).2).trans_le (ht.1 a ha).2.2
    obtain ⟨t, _, hu⟩ := ht.2 ⟨x, hx⟩ ⟨y, hy⟩
    have hax' := Finset.mem_Ico.mp hax
    have hbx' := Finset.mem_Ico.mp hbx
    have hₐ := hu ⟨a, ha⟩ ⟨hax'.1, hax'.2, Finset.mem_Ico.mp hay⟩
    have h_b := hu ⟨b, hb⟩ ⟨hbx'.1, hbx'.2, Finset.mem_Ico.mp hby⟩
    exact hne (congrArg Subtype.val (hₐ.trans h_b.symm))
  have hc := Finset.card_biUnion hd
  rw [unionEq, Finset.card_range] at hc
  simpa [ySupport, Nat.card_Ico] using hc.symm

private theorem odd_column {n x : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 7 n tiles) (hx : x < n) : (odds (vertical tiles x)).card = 1 := by
  let S := vertical tiles x
  have hs (t : GridTile) (hm : t ∈ S) : legal t.size :=
    (ht.1 t (Finset.mem_filter.mp hm).1).1
  have counts := sum_by_size S hs id
  have total := y_section ht hx
  change (∑ t ∈ S, t.size) = 7 at total
  change (∑ t ∈ S, t.size) = _ at counts
  have marked := sum_by_size S hs (fun s => if s ≠ 2 then 1 else 0)
  norm_num at marked
  simp only [id_eq] at counts
  have cardEq : (odds S).card = (bySize S 3).card + (bySize S 5).card + (bySize S 7).card := by
    rw [odds, Finset.card_eq_sum_ones, Finset.sum_filter]
    simpa only [ite_not] using marked
  rw [cardEq]
  omega

private theorem width_odd_tiles {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 7 n tiles) : n = (∑ t ∈ odds tiles, t.size) := by
  have hcard (x : ℕ) (hx : x < n) : ((odds tiles).filter (fun t => x ∈ xSupport t)).card = 1 := by
    have hsame : (odds tiles).filter (fun t => x ∈ xSupport t) = odds (vertical tiles x) := by
      ext t
      simp [odds, vertical, and_assoc, and_comm]
    rw [hsame]
    exact odd_column ht hx
  have hUnion : (odds tiles).biUnion xSupport = Finset.range n := by
    ext x
    constructor
    · intro hm
      obtain ⟨t, hmt, htx⟩ := Finset.mem_biUnion.mp hm
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp htx).2.trans_le
        (ht.1 t (Finset.mem_filter.mp hmt).1).2.1)
    · intro hx
      obtain ⟨t, hEq⟩ := Finset.card_eq_one.mp (hcard x (Finset.mem_range.mp hx))
      have hm : t ∈ (odds tiles).filter (fun t => x ∈ xSupport t) := by rw [hEq]; simp
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mp hm⟩
  have hd : Set.PairwiseDisjoint (↑(odds tiles)) xSupport := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
    have hn : x < n := (Finset.mem_Ico.mp hxa).2.trans_le
      (ht.1 a (Finset.mem_filter.mp (show a ∈ odds tiles from ha)).1).2.1
    obtain ⟨t, heq⟩ := Finset.card_eq_one.mp (hcard x hn)
    have ha' : a ∈ (odds tiles).filter (fun t => x ∈ xSupport t) := Finset.mem_filter.mpr ⟨ha, hxa⟩
    have hb' : b ∈ (odds tiles).filter (fun t => x ∈ xSupport t) := Finset.mem_filter.mpr ⟨hb, hxb⟩
    rw [heq] at ha' hb'
    exact hne ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm)
  have h := Finset.card_biUnion hd
  rw [hUnion, Finset.card_range] at h
  simpa [xSupport, Nat.card_Ico] using h


private theorem vert_disjoint {h n : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (hgrid : CertifiedGrid allow h n tiles) {a b : GridTile} (ha : a ∈ tiles)
    (hb : b ∈ tiles) (hne : a ≠ b) {x : ℕ}
    (hxa : a.x ≤ x ∧ x < a.x + a.size) (hxb : b.x ≤ x ∧ x < b.x + b.size) :
    a.y + a.size ≤ b.y ∨ b.y + b.size ≤ a.y := by
  by_contra! hoverlap
  obtain ⟨_, ax, ay⟩ := hgrid.1 a ha
  obtain ⟨_, _, by'⟩ := hgrid.1 b hb
  have apos : 0 < a.size := by omega
  have bpos : 0 < b.size := by omega
  let y := max a.y b.y
  have hya : y < a.y + a.size := max_lt (by omega) hoverlap.1
  have hyb : y < b.y + b.size := max_lt hoverlap.2 (by omega)
  let i : Fin n := ⟨x, hxa.2.trans_le ax⟩
  let j : Fin h := ⟨y, hya.trans_le ay⟩
  obtain ⟨_, _, huniq⟩ := hgrid.2 i j
  have hea := huniq ⟨a, ha⟩ ⟨hxa.1, hxa.2, le_max_left _ _, hya⟩
  have heb := huniq ⟨b, hb⟩ ⟨hxb.1, hxb.2, le_max_right _ _, hyb⟩
  exact hne (congrArg Subtype.val (hea.trans heb.symm))

private theorem five_y {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles)
    {a : GridTile} (ha : a ∈ tiles) (hsize : a.size = 5) : a.y = 0 ∨ a.y = 2 := by
  obtain ⟨_, ax, ay⟩ := ht.1 a ha
  by_contra! hn
  have hay : a.y = 1 := by omega
  have hax : a.x < n := by omega
  obtain ⟨b, hcov, _⟩ := ht.2 ⟨a.x, hax⟩ ⟨0, by decide⟩
  have hbY : b.val.y = 0 := Nat.eq_zero_of_le_zero hcov.2.2.1
  have hne : a ≠ b.val := by
    intro he
    rw [← he] at hbY
    omega
  have hd := vert_disjoint ht ha b.property hne
    (show a.x ≤ a.x ∧ a.x < a.x + a.size from ⟨le_rfl, by omega⟩)
    (show b.val.x ≤ a.x ∧ a.x < b.val.x + b.val.size from ⟨hcov.1, hcov.2.1⟩)
  have hsizeB := (ht.1 b.val b.property).1
  unfold legal at hsizeB
  omega

private def mark (reverse : Bool) (row : ℕ) : ℤ :=
  if (if reverse then 6 - row else row) % 3 = 1 then 0 else 1

private def edgeFive (reverse : Bool) (tiles : Finset GridTile) : Finset GridTile :=
  tiles.filter (fun t => t.size = 5 ∧ t.y = if reverse then 2 else 0)

private theorem small_tile_mark (reverse : Bool) (y s : Fin 8)
    (hsize : s.val = 2 ∨ s.val = 3 ∨ s.val = 5 ∨ s.val = 7)
    (hfit : y.val + s.val ≤ 7) (hfive : s.val = 5 → y.val = 0 ∨ y.val = 2) :
    (2 : ℤ) ∣ (s.val : ℤ) * (∑ j ∈ Finset.Ico y.val (y.val + s.val), mark reverse j) -
      (if s.val = 5 ∧ y.val = (if reverse then 2 else 0) then 1 else 0) -
      (if s.val = 7 then 1 else 0) := by
  revert reverse y s
  decide +kernel

private theorem marked_rows (reverse : Bool) :
    (∑ j ∈ Finset.range 7, mark reverse j) = 5 := by
  cases reverse <;> decide

private theorem marked_tile {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles)
    (reverse : Bool) (t : GridTile) (hm : t ∈ tiles) :
    (2 : ℤ) ∣ (∑ p ∈ tileCells t, mark reverse p.2) -
      (if t.size = 5 ∧ t.y = (if reverse then 2 else 0) then 1 else 0) -
      (if t.size = 7 then 1 else 0) := by
  have hf := (ht.1 t hm).2.2
  have hs := (ht.1 t hm).1
  have ex := small_tile_mark reverse ⟨t.y, by omega⟩ ⟨t.size, by omega⟩ hs hf (five_y ht hm)
  rw [tileCells, Finset.sum_product]
  simpa [Nat.card_Ico] using ex

private theorem marked_parity {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 7 n tiles) (reverse : Bool) :
    n % 2 = ((edgeFive reverse tiles).card + (bySize tiles 7).card) % 2 := by
  have h := Finset.dvd_sum (marked_tile ht reverse)
  have rcount : (∑ p ∈ cells 7 n, mark reverse p.2) = (n : ℤ) * 5 := by
    rw [cells, Finset.sum_product]
    simp [marked_rows]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_cells_as_tiles ht, rcount,
    ← Finset.sum_filter, ← Finset.sum_filter] at h
  norm_num [edgeFive, bySize] at h
  change (2 : ℤ) ∣ (n : ℤ) * 5 - ((edgeFive reverse tiles).card : ℤ) -
    ((bySize tiles 7).card : ℤ) at h
  omega

private theorem edgeFive_count {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles) :
    (bySize tiles 5).card = (edgeFive false tiles).card + (edgeFive true tiles).card := by
  have hd : Disjoint (edgeFive false tiles) (edgeFive true tiles) := by
    refine Finset.disjoint_left.mpr fun t h₀ h₂ => ?_
    have hy0 : t.y = 0 := ((Finset.mem_filter.mp h₀).2).2
    have hy2 : t.y = 2 := ((Finset.mem_filter.mp h₂).2).2
    omega
  have hu : bySize tiles 5 = edgeFive false tiles ∪ edgeFive true tiles := by
    ext t
    simp only [bySize, edgeFive, Finset.mem_filter, Finset.mem_union, Bool.false_eq_true,
      ite_false, ite_true]
    constructor
    · rintro ⟨hm, hs⟩
      rcases five_y ht hm hs with h | h
      · exact Or.inl ⟨hm, hs, h⟩
      · exact Or.inr ⟨hm, hs, h⟩
    · rintro (⟨hm, hs, _⟩ | ⟨hm, hs, _⟩) <;> exact ⟨hm, hs⟩
  rw [hu, Finset.card_union_of_disjoint hd]

private theorem odd_size_counts {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles) :
    n = 3 * (bySize tiles 3).card + 5 * (bySize tiles 5).card + 7 * (bySize tiles 7).card := by
  have h := width_odd_tiles ht
  rw [odds, Finset.sum_filter] at h
  rw [h]
  have hs := sum_by_size tiles (fun t hm => (ht.1 t hm).1) (fun s => if s ≠ 2 then s else 0)
  norm_num at hs ⊢
  exact hs

private theorem base_generators {n a p q c : ℕ} (hn : n = 3 * a + 5 * (p + q) + 7 * c)
    (hp : n % 2 = (p + c) % 2) (hq : n % 2 = (q + c) % 2) :
    ∃ i j k : ℕ, n = 6 * i + 10 * j + 13 * k + 7 * c := by
  by_cases he : a % 2 = 0
  · exact ⟨a / 2, (p + q) / 2, 0, by omega⟩
  · have hp' : 1 ≤ p := by omega
    have hq' : 1 ≤ q := by omega
    exact ⟨(a - 1) / 2, (p + q - 2) / 2, 1, by omega⟩

private theorem seven_counted {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles) :
    ∃ i j k : ℕ, n = 6 * i + 10 * j + 13 * k + 7 * (bySize tiles 7).card := by
  have h := odd_size_counts ht
  rw [edgeFive_count ht] at h
  exact base_generators h (marked_parity ht false) (marked_parity ht true)

private def shiftRight (w : ℕ) : SquareTile ↪ SquareTile where
  toFun t := { t with left := t.left + w }
  inj' := by
    rintro ⟨l, b, s⟩ ⟨l', b', s'⟩ heq
    cases SquareTile.mk.inj heq with
    | intro hl hs =>
      obtain ⟨hb, hside⟩ := hs
      have he : l = l' := add_right_cancel hl
      exact SquareTile.mk.injEq .. |>.mpr ⟨he, hb, hside⟩

private theorem append_tiling {allow : ℕ → Prop} {h u v : ℕ}
    (hu : SquareTileable allow h u) (hv : SquareTileable allow h v) :
    SquareTileable allow h (u + v) := by
  classical
  obtain ⟨A, hA, hallowA⟩ := hu
  obtain ⟨B, hB, hallowB⟩ := hv
  let S := A ∪ B.map (shiftRight u)
  have memS (t : SquareTile) : t ∈ S ↔ t ∈ A ∨ ∃ b ∈ B, shiftRight u b = t := by
    simp [S]
  have shifted (b : SquareTile) (x y : ℝ) :
      (shiftRight u b).covers x y ↔ b.covers (x - u) y := by
    change
      (b.left + u ≤ x ∧ x < b.left + u + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side) ↔
        (b.left ≤ x - u ∧ x - u < b.left + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side)
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, h₃, h₄⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [memS] at ht
    obtain ht | ⟨b, hb, rfl⟩ := ht
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hA.1 t ht
      exact ⟨hs, hl, hf, hw.trans (by exact_mod_cast Nat.le_add_right u v), hh⟩
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hB.1 b hb
      change 0 < b.side ∧ 0 ≤ b.left + u ∧ 0 ≤ b.bottom ∧
        b.left + u + b.side ≤ ((u + v : ℕ) : ℝ) ∧ b.bottom + b.side ≤ h
      rw [Nat.cast_add]
      exact ⟨hs, by positivity, hf, by linarith, hh⟩
  · intro x y hx hxw hy hyh
    rw [Nat.cast_add] at hxw
    by_cases hxu : x < (u : ℝ)
    · obtain ⟨a, ⟨ha, hac⟩, hunique⟩ := hA.2 x y hx hxu hy hyh
      refine ⟨a, ⟨(memS a).2 (Or.inl ha), hac⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
      · exact hunique t ⟨ht, htc⟩
      · have hbLeft := (hB.1 b hb).2.1
        have hxLeft := ((shifted b x y).1 htc).1
        exfalso
        linarith
    · have hxu' : (u : ℝ) ≤ x := le_of_not_gt hxu
      obtain ⟨b, ⟨hb, hbc⟩, hunique⟩ :=
        hB.2 (x - u) y (by linarith) (by linarith) hy hyh
      refine ⟨shiftRight u b, ⟨(memS _).2 (Or.inr ⟨b, hb, rfl⟩),
        (shifted b x y).2 hbc⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b', hb', rfl⟩ := (memS t).1 ht
      · have hw := (hA.1 t ht).2.2.2.1
        have hxRight := htc.2.1
        exfalso
        linarith
      · exact congrArg (shiftRight u) (hunique b' ⟨hb', (shifted b' x y).1 htc⟩)
  · intro t ht
    obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
    · exact hallowA t ht
    · exact hallowB b hb

private theorem one_column {allow : ℕ → Prop} (k q : ℕ) (hk : 0 < k)
    (hallow : allow k) : SquareTileable allow (q * k) k := by
  classical
  let t (i : ℕ) : SquareTile := ⟨0, (i : ℝ) * k, k⟩
  let tiles := (Finset.range q).image t
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ht (a : SquareTile) : a ∈ tiles ↔ ∃ i : ℕ, i < q ∧ t i = a := by
    simp [tiles]
  refine ⟨tiles, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    have hiq : ((i : ℝ) + 1) ≤ q := by exact_mod_cast hi
    refine ⟨hk, by simp [t], by simp [t]; positivity, by simp [t], ?_⟩
    simpa [t, Nat.cast_mul, add_mul] using mul_le_mul_of_nonneg_right hiq hkR.le
  · intro x y hx hxk hy hyq
    rw [Nat.cast_mul] at hyq
    have hyScaled : 0 ≤ y / (k : ℝ) := div_nonneg hy hkR.le
    let i := ⌊y / (k : ℝ)⌋₊
    have hil : (i : ℝ) ≤ y / k := Nat.floor_le hyScaled
    have hir : y / (k : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hyLower : (i : ℝ) * k ≤ y := (le_div_iff₀ hkR).1 hil
    have hyUpper : y < ((i : ℝ) + 1) * k := (div_lt_iff₀ hkR).1 hir
    have hiq : i < q := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hyLower.trans_lt hyq) hkR.le)
    refine ⟨t i, ⟨(ht _).2 ⟨i, hiq, rfl⟩, ?_⟩, ?_⟩
    · have hyUpper' : y < (i : ℝ) * k + k := by simpa [add_mul] using hyUpper
      simpa [t, SquareTile.covers] using And.intro hx (And.intro hxk (And.intro hyLower hyUpper'))
    · rintro a ⟨ha, hac⟩
      obtain ⟨j, hj, rfl⟩ := (ht a).1 ha
      have hjLower : (j : ℝ) * k ≤ y := hac.2.2.1
      have hjUpper' : y < (j : ℝ) * k + k := hac.2.2.2
      have hjUpper : y < ((j : ℝ) + 1) * k := by simpa [add_mul] using hjUpper'
      have hji : j = i := by
        rcases lt_trichotomy j i with hjlt | heq | hjgt
        · have hs : ((j : ℝ) + 1) ≤ i := by exact_mod_cast hjlt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
        · exact heq
        · have hs : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hjgt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
      rw [hji]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    exact hallow

private def swapTile : SquareTile ↪ SquareTile where
  toFun t := ⟨t.bottom, t.left, t.side⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hb, hl, hs⟩ := SquareTile.mk.inj h
    exact (SquareTile.mk.injEq ..).mpr ⟨hl, hb, hs⟩

private theorem transpose_tiling {allow : ℕ → Prop} {h w : ℕ}
    (ht : SquareTileable allow h w) : SquareTileable allow w h := by
  obtain ⟨tiles, htiles, hallow⟩ := ht
  let T := tiles.map swapTile
  have htCov (t : SquareTile) (x y : ℝ) : (swapTile t).covers x y ↔ t.covers y x := by
    change (t.bottom ≤ x ∧ x < t.bottom + t.side ∧ t.left ≤ y ∧ y < t.left + t.side) ↔
      (t.left ≤ y ∧ y < t.left + t.side ∧ t.bottom ≤ x ∧ x < t.bottom + t.side)
    tauto
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hp, hl, hb, hw, hh⟩ := htiles.1 s hs
    exact ⟨hp, hb, hl, hh, hw⟩
  · intro x y hx hX hy hY
    obtain ⟨t, ⟨ht, hc⟩, huniq⟩ := htiles.2 y x hy hY hx hX
    refine ⟨swapTile t, ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, (htCov t x y).2 hc⟩, ?_⟩
    rintro s ⟨hs, hsc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact congrArg swapTile (huniq a ⟨ha, (htCov a x y).1 hsc⟩)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact hallow s hs

private theorem stack_tiling {allow : ℕ → Prop} {a b w : ℕ}
    (ha : SquareTileable allow a w) (hb : SquareTileable allow b w) :
    SquareTileable allow (a + b) w :=
  transpose_tiling (append_tiling (transpose_tiling ha) (transpose_tiling hb))

private theorem empty_width (allow : ℕ → Prop) (h : ℕ) : SquareTileable allow h 0 := by
  refine ⟨∅, ⟨by simp, ?_⟩, by simp⟩
  intro x y hx hx0 _ _
  norm_num at hx0
  exact (not_lt_of_ge hx hx0).elim

private theorem repeat_columns {allow : ℕ → Prop} {h k : ℕ}
    (hcol : SquareTileable allow h k) (q : ℕ) : SquareTileable allow h (q * k) := by
  induction q with
  | zero => simpa using empty_width allow h
  | succ q ih => simpa [Nat.succ_mul] using append_tiling ih hcol

private theorem grid (k: ℕ) (hk : 0 < k) (hallow : allow235 k) (a b : ℕ) :
    SquareTileable allow235 (a * k) (b * k) :=
  repeat_columns (one_column k a hk hallow) b

private theorem six_high (n : ℕ) (hn : 2 ≤ n) : SquareTileable allow235 6 n := by
  have widthTwo : SquareTileable allow235 6 2 := one_column 2 3 (by decide) (Or.inl rfl)
  have widthThree : SquareTileable allow235 6 3 := one_column 3 2 (by decide) (Or.inr (Or.inl rfl))
  by_cases heven : n % 2 = 0
  · have he : (n / 2) * 2 = n := by omega
    simpa [he] using repeat_columns widthTwo (n / 2)
  · have ho : ((n - 3) / 2) * 2 + 3 = n := by omega
    simpa [ho] using append_tiling (repeat_columns widthTwo ((n - 3) / 2)) widthThree

private def seven_by_thirteen_tiles : Finset GridTile := {
  ⟨0, 2, 5⟩, ⟨8, 0, 5⟩, ⟨5, 2, 3⟩,
  ⟨0, 0, 2⟩, ⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨6, 0, 2⟩,
  ⟨5, 5, 2⟩, ⟨7, 5, 2⟩, ⟨9, 5, 2⟩, ⟨11, 5, 2⟩ }

private theorem seven_by_thirteen : SquareTileable allow235 7 13 := by
  let (k : ℕ) : Decidable (allow235 k) := by
    unfold allow235
    infer_instance
  refine tile_of_grid seven_by_thirteen_tiles (fun s hs => ?_) (by decide) ?_
  · rcases hs with h | h | h <;> omega
  have hcells (i : Fin 13) (j : Fin 7) :
      (seven_by_thirteen_tiles.filter (fun t => t.covers i j)).card = 1 := by
    revert i j
    decide
  intro i j
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hcells i j)
  have htmem : t ∈ seven_by_thirteen_tiles.filter (fun t => t.covers i j) := by
    rw [ht]
    simp
  obtain ⟨htile, hcover⟩ := Finset.mem_filter.mp htmem
  refine ⟨⟨t, htile⟩, hcover, ?_⟩
  intro s hs
  apply Subtype.ext
  have hsmem : s.val ∈ seven_by_thirteen_tiles.filter (fun t => t.covers i j) :=
    Finset.mem_filter.mpr ⟨s.property, hs⟩
  rw [ht] at hsmem
  exact Finset.mem_singleton.mp hsmem

private theorem seven_certified_widen {allow : ℕ → Prop} {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid allow 7 n tiles) (hl : ∀ s, allow s → legal s) :
    CertifiedGrid legal 7 n tiles := by
  refine ⟨?_, ht.2⟩
  intro t hm
  obtain ⟨hs, hx, hy⟩ := ht.1 t hm
  exact ⟨hl t.size hs, hx, hy⟩

private theorem seven_necessary_plain {n : ℕ} (ht : SquareTileable allow235 7 n) :
    ∃ a b c : ℕ, n = 6 * a + 10 * b + 13 * c := by
  have hp : ∀ s, allow235 s → 0 < s := by
    intro s hs
    rcases hs with hm | hm | hm <;> omega
  obtain ⟨tiles, hg⟩ := (squareTileable_iff_certifiedGrid hp).mp ht
  have actual : CertifiedGrid legal 7 n tiles :=
    seven_certified_widen hg (fun _ h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
  obtain ⟨a, b, c, he⟩ := seven_counted actual
  have h7 : (bySize tiles 7).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t hm
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hm
    have hallow := (hg.1 t ht).1
    rcases hallow with h | h | h <;> omega
  exact ⟨a, b, c, by omega⟩

private theorem seven_necessary_with_seven {n : ℕ} (ht : SquareTileable allow2357 7 n) :
    ∃ a b c : ℕ, n = 6 * a + 7 * b + 10 * c := by
  have hp : ∀ s, allow2357 s → 0 < s := by
    intro s hs
    rcases hs with ((hm | hm | hm) | hm) <;> omega
  obtain ⟨tiles, hg⟩ := (squareTileable_iff_certifiedGrid hp).mp ht
  have actual : CertifiedGrid legal 7 n tiles :=
    seven_certified_widen hg (fun _ h => by
      rcases h with ((h | h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  obtain ⟨a, b, c, he⟩ := seven_counted actual
  exact ⟨a + c, (bySize tiles 7).card + c, b, by omega⟩

private theorem seven_by_six : SquareTileable allow235 7 6 :=
  transpose_tiling (six_high 7 (by decide))

private theorem seven_by_ten : SquareTileable allow235 7 10 :=
  stack_tiling (grid 2 (by decide) (Or.inl rfl) 1 5)
    (grid 5 (by decide) (Or.inr (Or.inr rfl)) 1 2)

private theorem seven_construct_plain {n : ℕ} (h : ∃ a b c : ℕ, n = 6*a + 10*b + 13*c) :
    SquareTileable allow235 7 n := by
  obtain ⟨a, b, c, rfl⟩ := h
  simpa [Nat.mul_comm] using append_tiling
    (append_tiling (repeat_columns seven_by_six a) (repeat_columns seven_by_ten b))
    (repeat_columns seven_by_thirteen c)

private theorem seven_construct_with_seven {n : ℕ} (h : ∃ a b c : ℕ, n = 6*a + 7*b + 10*c) :
    SquareTileable allow2357 7 n := by
  have widen (w : ℕ) (h : SquareTileable allow235 7 w) : SquareTileable allow2357 7 w := by
    obtain ⟨tiles, ht, hallow⟩ := h
    exact ⟨tiles, ht, fun t hm => Or.inl (hallow t hm)⟩
  have seven : SquareTileable allow2357 7 7 := one_column 7 1 (by decide) (Or.inr rfl)
  obtain ⟨a, b, c, rfl⟩ := h
  simpa [Nat.mul_comm] using append_tiling
    (append_tiling (repeat_columns (widen 6 seven_by_six) a) (repeat_columns seven b))
    (repeat_columns (widen 10 seven_by_ten) c)

private theorem unique_grid_cover {h w : ℕ} {tiles : Finset GridTile}
    (hcells : ∀ (i : Fin w) (j : Fin h), (tiles.filter (fun t => t.covers i j)).card = 1) :
    ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j := by
  intro i j
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hcells i j)
  have htmem : t ∈ tiles.filter (fun t => t.covers i j) := by
    rw [ht]
    simp
  obtain ⟨htile, hcover⟩ := Finset.mem_filter.mp htmem
  refine ⟨⟨t, htile⟩, hcover, ?_⟩
  intro s hs
  apply Subtype.ext
  have hsmem : s.val ∈ tiles.filter (fun t => t.covers i j) :=
    Finset.mem_filter.mpr ⟨s.property, hs⟩
  rw [ht] at hsmem
  exact Finset.mem_singleton.mp hsmem

private def nine_by_ten_tiles : Finset GridTile := {
  ⟨0, 4, 5⟩, ⟨5, 4, 5⟩,
  ⟨0, 0, 2⟩, ⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨6, 0, 2⟩, ⟨8, 0, 2⟩,
  ⟨0, 2, 2⟩, ⟨2, 2, 2⟩, ⟨4, 2, 2⟩, ⟨6, 2, 2⟩, ⟨8, 2, 2⟩ }

private def nine_by_fourteen_tiles : Finset GridTile := {
  ⟨0, 2, 7⟩, ⟨7, 2, 7⟩,
  ⟨0, 0, 2⟩, ⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨6, 0, 2⟩, ⟨8, 0, 2⟩,
  ⟨10, 0, 2⟩, ⟨12, 0, 2⟩ }

private theorem nine_by_ten : SquareTileable allow235 9 10 := by
  let (k : ℕ) : Decidable (allow235 k) := by
    unfold allow235
    infer_instance
  refine tile_of_grid nine_by_ten_tiles (fun k h => ?_) (by decide) (unique_grid_cover ?_)
  · rcases h with h | h | h <;> omega
  · decide

private theorem nine_by_fourteen : SquareTileable allow2357 9 14 := by
  let (k : ℕ) : Decidable (allow2357 k) := by
    unfold allow2357 allow235
    infer_instance
  refine tile_of_grid nine_by_fourteen_tiles (fun k h => ?_) (by decide) (unique_grid_cover ?_)
  · rcases h with ((h | h | h) | h) <;> omega
  · decide

private theorem nine_width_construct_without_seven {n : ℕ} (hn : ∃ a b : ℕ, n = 3*a + 10*b) :
    SquareTileable allow235 9 n := by
  obtain ⟨a, b, rfl⟩ := hn
  have h₃ : SquareTileable allow235 9 3 :=
    one_column 3 3 (by decide) (Or.inr (Or.inl rfl))
  simpa [Nat.mul_comm] using
    append_tiling (repeat_columns h₃ a) (repeat_columns nine_by_ten b)

private theorem weaken_allow {h w : ℕ} (ht : SquareTileable allow235 h w) :
    SquareTileable allow2357 h w := by
  obtain ⟨tiles, htiles, hallow⟩ := ht
  exact ⟨tiles, htiles, fun t ht => Or.inl (hallow t ht)⟩

private theorem nine_width_construct_with_seven {n : ℕ} (hn : ∃ a b c : ℕ, n = 3*a + 10*b + 14*c) :
    SquareTileable allow2357 9 n := by
  obtain ⟨a, b, c, rfl⟩ := hn
  have h₁ : SquareTileable allow2357 9 (3*a + 10*b) :=
    weaken_allow (nine_width_construct_without_seven ⟨a, b, rfl⟩)
  simpa [Nat.mul_comm] using append_tiling h₁ (repeat_columns nine_by_fourteen c)

private theorem generated_without_seven {n a b : ℕ} (hn : n = 3 * a + 5 * b) (hb : b ≠ 1) :
    ∃ a' b' : ℕ, n = 3 * a' + 10 * b' := by
  by_cases he : b % 2 = 0
  · exact ⟨a, b / 2, by omega⟩
  · exact ⟨a + 5, (b - 3) / 2, by omega⟩

private theorem class_zero {n : ℕ} (hn : n % 3 = 0) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c :=
  ⟨n / 3, 0, 0, by omega⟩

private theorem class_one {n : ℕ} (hn : n % 3 = 1) (hmin : 10 ≤ n) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c :=
  ⟨(n - 10) / 3, 1, 0, by omega⟩

private theorem class_two {n : ℕ} (hn : n % 3 = 2) (hmin : 14 ≤ n) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c :=
  ⟨(n - 14) / 3, 0, 1, by omega⟩

private theorem generated_with_seven {n a b c : ℕ} (hn : n = 3 * a + 5 * b + 7 * c)
    (hbc : b + c ≠ 1) : ∃ a' b' c' : ℕ, n = 3 * a' + 10 * b' + 14 * c' := by
  by_cases h0 : n % 3 = 0
  · exact class_zero h0
  by_cases h1 : n % 3 = 1
  · apply class_one h1
    by_contra! hmin
    have hb : b ≤ 1 := by omega
    have hc : c ≤ 1 := by omega
    interval_cases b <;> interval_cases c <;> omega
  apply class_two (by omega)
  by_contra! hmin
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases b <;> interval_cases c <;> omega

private theorem large_starts_even {n : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (hgrid : CertifiedGrid allow 9 n tiles) (hmin : ∀ s, allow s → 2 ≤ s)
    {a : GridTile} (ha : a ∈ tiles) (hsize : a.size = 5 ∨ a.size = 7) :
    a.y % 2 = 0 := by
  obtain ⟨_, hright, htop⟩ := hgrid.1 a ha
  have hx : a.x < n := by omega
  let x : Fin n := ⟨a.x, hx⟩
  have hxa : a.x ≤ a.x ∧ a.x < a.x + a.size := ⟨le_rfl, by omega⟩
  by_contra! hn
  have hy : a.y = 1 ∨ a.y = 3 := by omega
  rcases hy with hy | hy
  · obtain ⟨b, hbCovers, _⟩ := hgrid.2 x ⟨0, by decide⟩
    obtain ⟨hbAllow, _, hbound⟩ := hgrid.1 b.val b.property
    have hbmin := hmin b.val.size hbAllow
    have hbX : b.val.x ≤ a.x ∧ a.x < b.val.x + b.val.size :=
      ⟨hbCovers.1, hbCovers.2.1⟩
    have hbY : b.val.y = 0 := Nat.eq_zero_of_le_zero hbCovers.2.2.1
    have hab : a ≠ b.val := by
      intro he
      rw [← he] at hbY
      omega
    have h := vert_disjoint hgrid ha b.property hab hxa hbX
    omega
  · have htop' : a.y + a.size = 8 := by omega
    let y : Fin 9 := ⟨8, by decide⟩
    obtain ⟨b, hbCovers, _⟩ := hgrid.2 x y
    obtain ⟨hbAllow, _, hbound⟩ := hgrid.1 b.val b.property
    have hbmin := hmin b.val.size hbAllow
    have hbX : b.val.x ≤ a.x ∧ a.x < b.val.x + b.val.size :=
      ⟨hbCovers.1, hbCovers.2.1⟩
    have hbY : 8 < b.val.y + b.val.size := hbCovers.2.2.2
    have hab : a ≠ b.val := by
      intro he
      rw [← he] at hbY
      omega
    have h := vert_disjoint hgrid ha b.property hab hxa hbX
    omega

private theorem large_projection_disjoint {n : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (hgrid : CertifiedGrid allow 9 n tiles)
    {a b : GridTile} (ha : a ∈ tiles) (hb : b ∈ tiles) (hne : a ≠ b)
    (hsizeA : 5 ≤ a.size) (hsizeB : 5 ≤ b.size) :
    Disjoint (Finset.Ico a.x (a.x + a.size)) (Finset.Ico b.x (b.x + b.size)) := by
  refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
  obtain ⟨_, _, ay⟩ := hgrid.1 a ha
  obtain ⟨_, _, by'⟩ := hgrid.1 b hb
  have h := vert_disjoint hgrid ha hb hne (Finset.mem_Ico.mp hxa) (Finset.mem_Ico.mp hxb)
  omega

private def sign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

private theorem sign_two (n : ℕ) : sign n + sign (n + 1) = 0 := by
  unfold sign
  split <;> split <;> omega

private theorem short_segment (n s : ℕ) (hs : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 7) :
    ∑ i ∈ Finset.Ico n (n+s), sign i = if s % 2 = 0 then 0 else sign n := by
  have hsum (k : ℕ) :
      (∑ i ∈ Finset.Ico n (n + (k + 2)), sign i) =
        (∑ i ∈ Finset.Ico n (n + k), sign i) := by
    have h₁ : n + (k + 2) = n + (k + 1) + 1 := by omega
    have h₂ : n + (k + 1) = n + k + 1 := by omega
    rw [h₁, Finset.sum_Ico_succ_top (by omega), h₂, Finset.sum_Ico_succ_top (by omega)]
    have hs' := sign_two (n + k)
    omega
  have zero : (∑ i ∈ Finset.Ico n (n + 0), sign i) = 0 := by simp
  have one : (∑ i ∈ Finset.Ico n (n + 1), sign i) = sign n := by
    rw [Finset.sum_Ico_succ_top le_rfl]
    simp
  rcases hs with rfl | rfl | rfl | rfl
  · exact (hsum 0).trans zero
  · exact (hsum 1).trans one
  · exact (hsum 3).trans ((hsum 1).trans one)
  · exact (hsum 5).trans ((hsum 3).trans ((hsum 1).trans one))


private theorem row_weight (t : GridTile) (hs : t.size = 2 ∨ t.size = 3 ∨ t.size = 5 ∨ t.size = 7) :
    (∑ p ∈ tileCells t, sign p.2) =
      (t.size : ℤ) * (if t.size % 2 = 0 then 0 else sign t.y) := by
  rw [tileCells, Finset.sum_product]
  simp [short_segment t.y t.size hs, Nat.card_Ico]

private theorem column_weight (t : GridTile) (hs : t.size = 2 ∨ t.size = 3 ∨ t.size = 5 ∨ t.size = 7) :
    (∑ p ∈ tileCells t, sign p.1) =
      (t.size : ℤ) * (if t.size % 2 = 0 then 0 else sign t.x) := by
  rw [tileCells, Finset.sum_product_right]
  simp [short_segment t.x t.size hs, Nat.card_Ico]

private theorem total_row_weight (n : ℕ) : (∑ p ∈ cells 9 n, sign p.2) = n := by
  have yes : ∑ i ∈ Finset.range 9, sign i = 1 := by decide
  rw [cells, Finset.sum_product]
  simp [yes]

private theorem total_column_weight (n : ℕ) :
    (∑ p ∈ cells 9 n, sign p.1) = 9 * ∑ i ∈ Finset.range n, sign i := by
  rw [cells, Finset.sum_product_right]
  simp

private def large (tiles : Finset GridTile) : Finset GridTile :=
  tiles.filter (fun t => 5 ≤ t.size)

private theorem large_sum_le_width {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 9 n tiles) : (∑ t ∈ large tiles, t.size) ≤ n := by
  let lx (t : GridTile) := Finset.Ico t.x (t.x + t.size)
  have hd : Set.PairwiseDisjoint (↑(large tiles)) lx := by
    intro a ha b hb hab
    have h₁ := Finset.mem_filter.mp (show a ∈ large tiles from ha)
    have h₂ := Finset.mem_filter.mp (show b ∈ large tiles from hb)
    exact large_projection_disjoint ht h₁.1 h₂.1 hab h₁.2 h₂.2
  have hsub : (large tiles).biUnion lx ⊆ Finset.range n := by
    intro x hx
    obtain ⟨t, ht₁, htx⟩ := Finset.mem_biUnion.mp hx
    have hx₁ := (Finset.mem_Ico.mp htx).2
    exact Finset.mem_range.mpr (hx₁.trans_le (ht.1 t (Finset.mem_filter.mp ht₁).1).2.1)
  have hc := Finset.card_le_card hsub
  simpa [Finset.card_biUnion hd, lx, Nat.card_Ico] using hc

private theorem large_sum_counts {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 9 n tiles) :
    (∑ t ∈ large tiles, t.size) = 5 * (bySize tiles 5).card + 7 * (bySize tiles 7).card := by
  have hs : ∑ t ∈ large tiles, t.size =
      ∑ t ∈ tiles, ((if t.size = 5 then 5 else 0) + (if t.size = 7 then 7 else 0)) := by
    rw [large, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t hmem
    have h := (ht.1 t hmem).1
    unfold legal at h
    rcases h with h | h | h | h <;> simp [h]
  rw [hs, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp [bySize, Nat.mul_comm]

private theorem row_divisible {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 9 n tiles) :
    (3 : ℤ) ∣ (n : ℤ) - (∑ t ∈ large tiles, (t.size : ℤ)) := by
  have hm : ∀ s, legal s → 2 ≤ s := by
    rintro s (h | h | h | h) <;> omega
  have hstep (t : GridTile) (hmem : t ∈ tiles) :
      (3 : ℤ) ∣ (∑ p ∈ tileCells t, sign p.2) - (if 5 ≤ t.size then (t.size : ℤ) else 0) := by
    have hs := (ht.1 t hmem).1
    rw [row_weight t hs]
    rcases hs with h | h | h | h
    · simp [h]
    · simp [h]
    · have he := large_starts_even ht hm hmem (Or.inl h)
      simp [h, sign, he]
    · have he := large_starts_even ht hm hmem (Or.inr h)
      simp [h, sign, he]
  have hsum := Finset.dvd_sum hstep
  rw [Finset.sum_sub_distrib, ← sum_cells_as_tiles ht, total_row_weight, ← Finset.sum_filter] at hsum
  exact hsum

private theorem large_card_counts {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 9 n tiles) :
    (large tiles).card = (bySize tiles 5).card + (bySize tiles 7).card := by
  have hu : large tiles = bySize tiles 5 ∪ bySize tiles 7 := by
    ext t
    simp only [large, bySize, Finset.mem_filter, Finset.mem_union]
    by_cases hm : t ∈ tiles
    · have hs := (ht.1 t hm).1
      unfold legal at hs
      rcases hs with h | h | h | h <;> simp [hm, h]
    · simp [hm]
  have hd : Disjoint (bySize tiles 5) (bySize tiles 7) := by
    refine Finset.disjoint_left.mpr fun q h₅ h₇ => ?_
    have h₅' := (Finset.mem_filter.mp h₅).2
    have h₇' := (Finset.mem_filter.mp h₇).2
    omega
  rw [hu, Finset.card_union_of_disjoint hd]

private theorem not_one_large {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 9 n tiles) :
    (large tiles).card ≠ 1 := by
  classical
  intro hc
  obtain ⟨t, htone⟩ := Finset.card_eq_one.mp hc
  have hlarge : t ∈ large tiles := by rw [htone]; simp
  obtain ⟨htmem, htSize⟩ := Finset.mem_filter.mp hlarge
  have hweight : (3 : ℤ) ∣ ∑ t ∈ tiles, ∑ p ∈ tileCells t, sign p.1 := by
    rw [← sum_cells_as_tiles ht, total_column_weight]
    exact ⟨3 * ∑ i ∈ Finset.range n, sign i, by ring⟩
  have hsmall : (3 : ℤ) ∣ ∑ u ∈ tiles.erase t, ∑ p ∈ tileCells u, sign p.1 := by
    apply Finset.dvd_sum
    intro u hu
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
    have hnot : ¬5 ≤ u.size := by
      intro huSize
      have h : u ∈ large tiles := Finset.mem_filter.mpr ⟨hu, huSize⟩
      rw [htone] at h
      exact hne (Finset.mem_singleton.mp h)
    have hlegal := (ht.1 u hu).1
    rw [column_weight u hlegal]
    have hfine : u.size = 2 ∨ u.size = 3 := by
      unfold legal at hlegal
      omega
    rcases hfine with hs | hs <;> simp [hs]
  have hdecomp := Finset.sum_erase_add (f := fun u => ∑ p ∈ tileCells u, sign p.1) tiles htmem
  have hdifference := dvd_sub hweight hsmall
  rw [← hdecomp, add_sub_cancel_left] at hdifference
  have hlegal := (ht.1 t htmem).1
  rw [column_weight t hlegal] at hdifference
  have hsz : t.size = 5 ∨ t.size = 7 := by
    unfold legal at hlegal
    omega
  rcases hsz with h₅ | h₇
  · by_cases hx : t.x % 2 = 0 <;> norm_num [h₅, sign, hx] at hdifference
  · by_cases hx : t.x % 2 = 0 <;> norm_num [h₇, sign, hx] at hdifference

private theorem tile_width_formula {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 9 n tiles) :
    ∃ a : ℕ, n = 3 * a + 5 * (bySize tiles 5).card + 7 * (bySize tiles 7).card := by
  have hb := large_sum_le_width ht
  rw [large_sum_counts ht] at hb
  have hd := row_divisible ht
  have hc : (∑ t ∈ large tiles, (t.size : ℤ)) =
      5 * ((bySize tiles 5).card : ℤ) + 7 * ((bySize tiles 7).card : ℤ) := by
    exact_mod_cast large_sum_counts ht
  rw [hc] at hd
  obtain ⟨a, ha⟩ := hd
  have hsign : 0 ≤ a := by omega
  refine ⟨a.toNat, ?_⟩
  have he : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hsign
  omega

private theorem certified_widen {allow : ℕ → Prop} {n : ℕ} {tiles : Finset GridTile}
    (h : CertifiedGrid allow 9 n tiles) (hl : ∀ s, allow s → legal s) :
    CertifiedGrid legal 9 n tiles := by
  refine ⟨?_, h.2⟩
  intro t hm
  obtain ⟨hs, hx, hy⟩ := h.1 t hm
  exact ⟨hl t.size hs, hx, hy⟩

private theorem needs_width_without_seven {n : ℕ} (h : SquareTileable allow235 9 n) :
    ∃ a b : ℕ, n = 3 * a + 10 * b := by
  have hp : ∀ s, allow235 s → 0 < s := by
    intro s hs
    rcases hs with he | he | he <;> omega
  obtain ⟨tiles, ht⟩ := (squareTileable_iff_certifiedGrid hp).mp h
  have ht' : CertifiedGrid legal 9 n tiles :=
    certified_widen ht (fun _ h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
  have h7 : (bySize tiles 7).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t hmem
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hs, _, _⟩ := ht.1 t hm
    rcases hs with hs | hs | hs <;> omega
  obtain ⟨a, ha⟩ := tile_width_formula ht'
  have hc := large_card_counts ht'
  rw [h7, add_zero] at hc
  have hnot : (bySize tiles 5).card ≠ 1 := by
    rw [← hc]
    exact not_one_large ht'
  rw [h7, Nat.mul_zero, add_zero] at ha
  exact generated_without_seven ha hnot

private theorem needs_width_with_seven {n : ℕ} (h : SquareTileable allow2357 9 n) :
    ∃ a b c : ℕ, n = 3 * a + 10 * b + 14 * c := by
  have hp : ∀ s, allow2357 s → 0 < s := by
    intro s hs
    rcases hs with ((he | he | he) | he) <;> omega
  obtain ⟨tiles, ht⟩ := (squareTileable_iff_certifiedGrid hp).mp h
  have ht' : CertifiedGrid legal 9 n tiles :=
    certified_widen ht (fun _ h => by
      rcases h with ((h | h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  obtain ⟨a, ha⟩ := tile_width_formula ht'
  have hnot : (bySize tiles 5).card + (bySize tiles 7).card ≠ 1 := by
    rw [← large_card_counts ht']
    exact not_one_large ht'
  exact generated_with_seven ha hnot

private theorem base_eleven : SquareTileable allow235 11 11 := by
  have sideFive : SquareTileable allow235 5 5 := grid 5 (by decide) (Or.inr (Or.inr rfl)) 1 1
  have sideFiveSix : SquareTileable allow235 5 6 := transpose_tiling (six_high 5 (by decide))
  exact stack_tiling (six_high 11 (by decide)) (append_tiling sideFive sideFiveSix)

private theorem base_thirteen : SquareTileable allow235 13 13 :=
  stack_tiling (six_high 13 (by decide)) seven_by_thirteen

private theorem square_refining :
    ∀ s : ℕ, 2 ≤ s → s ≠ 7 → SquareTileable allow235 s s := by
  intro s hs h7
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h2 : s % 2 = 0
    · have hn : (s / 2) * 2 = s := by omega
      simpa [hn] using grid 2 (by decide) (Or.inl rfl) (s / 2) (s / 2)
    by_cases h3 : s % 3 = 0
    · have hn : (s / 3) * 3 = s := by omega
      simpa [hn] using grid 3 (by decide) (Or.inr (Or.inl rfl)) (s / 3) (s / 3)
    by_cases h5 : s = 5
    · subst s
      exact grid 5 (by decide) (Or.inr (Or.inr rfl)) 1 1
    by_cases h11 : s = 11
    · subst s
      exact base_eleven
    by_cases h13 : s = 13
    · subst s
      exact base_thirteen
    have hsmall : 2 ≤ s - 6 := by omega
    have hlarge : s - 6 < s := by omega
    have hvalid : s - 6 ≠ 7 := by omega
    have hsq := ih (s - 6) hlarge hsmall hvalid
    have hsum : s - 6 + 6 = s := by omega
    have htop := append_tiling hsq (transpose_tiling (six_high (s - 6) hsmall))
    rw [hsum] at htop
    simpa [hsum] using stack_tiling htop (six_high s hs)

private def figure_three_tiles_13 : Finset GridTile := {
  ⟨9, 0, 2⟩, ⟨9, 2, 2⟩, ⟨9, 4, 2⟩, ⟨9, 6, 2⟩, ⟨11, 0, 2⟩, ⟨11, 2, 2⟩, ⟨11, 4, 2⟩, ⟨11, 6, 2⟩, ⟨4, 8, 3⟩, ⟨7, 8, 3⟩, ⟨10, 8, 3⟩, ⟨0, 3, 2⟩, ⟨0, 5, 2⟩, ⟨0, 7, 2⟩, ⟨0, 9, 2⟩, ⟨2, 3, 2⟩, ⟨2, 5, 2⟩, ⟨2, 7, 2⟩, ⟨2, 9, 2⟩, ⟨0, 0, 3⟩, ⟨3, 0, 3⟩, ⟨6, 0, 3⟩, ⟨4, 3, 5⟩ }

private def figure_three_tiles_14 : Finset GridTile := {
  ⟨12, 0, 2⟩, ⟨12, 2, 2⟩, ⟨12, 4, 2⟩, ⟨12, 6, 2⟩, ⟨2, 8, 3⟩, ⟨5, 8, 3⟩, ⟨8, 8, 3⟩, ⟨11, 8, 3⟩, ⟨0, 3, 2⟩, ⟨0, 5, 2⟩, ⟨0, 7, 2⟩, ⟨0, 9, 2⟩, ⟨0, 0, 3⟩, ⟨3, 0, 3⟩, ⟨6, 0, 3⟩, ⟨9, 0, 3⟩, ⟨2, 3, 5⟩, ⟨7, 3, 5⟩ }

private theorem figure_three₁ : SquareTileable allow235 11 13 := by
  let (k : ℕ) : Decidable (allow235 k) := by
    unfold allow235
    infer_instance
  refine tile_of_grid figure_three_tiles_13 (fun s hs => ?_) (by decide) (unique_grid_cover (by decide))
  rcases hs with h | h | h <;> omega

private theorem figure_three₂ : SquareTileable allow235 11 14 := by
  let (k : ℕ) : Decidable (allow235 k) := by
    unfold allow235
    infer_instance
  refine tile_of_grid figure_three_tiles_14 (fun s hs => ?_) (by decide) (unique_grid_cover (by decide))
  rcases hs with h | h | h <;> omega

private theorem width_ten (n : ℕ) (hl : 10 ≤ n) (hu : n ≤ 15) :
    SquareTileable allow235 10 n := by
  have pair : ∃ a b : ℕ, a * 2 + b * 5 = n := by
    have choices : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
    rcases choices with he | he | he | he | he | he
    · exact ⟨0, 2, by omega⟩
    · exact ⟨3, 1, by omega⟩
    · exact ⟨6, 0, by omega⟩
    · exact ⟨4, 1, by omega⟩
    · exact ⟨7, 0, by omega⟩
    · exact ⟨0, 3, by omega⟩
  obtain ⟨a, b, rfl⟩ := pair
  exact append_tiling (grid 2 (by decide) (Or.inl rfl) 5 a)
    (grid 5 (by decide) (Or.inr (Or.inr rfl)) 2 b)

private theorem width_fifteen (n : ℕ) (hl : 10 ≤ n) (hu : n ≤ 15) :
    SquareTileable allow235 15 n := by
  have pair : ∃ a b : ℕ, a * 3 + b * 5 = n := by
    have choices : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
    rcases choices with he | he | he | he | he | he
    · exact ⟨0, 2, by omega⟩
    · exact ⟨2, 1, by omega⟩
    · exact ⟨4, 0, by omega⟩
    · exact ⟨1, 2, by omega⟩
    · exact ⟨3, 1, by omega⟩
    · exact ⟨5, 0, by omega⟩
  obtain ⟨a, b, rfl⟩ := pair
  exact append_tiling (grid 3 (by decide) (Or.inr (Or.inl rfl)) 5 a)
    (grid 5 (by decide) (Or.inr (Or.inr rfl)) 3 b)

private theorem small_upper {h w : ℕ} (h10 : 10 ≤ h) (h15 : h ≤ 15)
    (w10 : 10 ≤ w) (w15 : w ≤ 15) (horder : h ≤ w) : SquareTileable allow235 h w := by
  by_cases hten : h = 10
  · subst h
    exact width_ten w w10 w15
  by_cases hfifteen : w = 15
  · subst w
    exact transpose_tiling (width_fifteen h h10 h15)
  by_cases htwelve : h = 12
  · subst h
    exact stack_tiling (six_high w (by omega)) (six_high w (by omega))
  by_cases wtwelve : w = 12
  · subst w
    exact transpose_tiling (stack_tiling (six_high h (by omega)) (six_high h (by omega)))
  have possible :
      (h = 11 ∧ w = 11) ∨ (h = 11 ∧ w = 13) ∨ (h = 11 ∧ w = 14) ∨
      (h = 13 ∧ w = 13) ∨ (h = 13 ∧ w = 14) ∨ (h = 14 ∧ w = 14) := by omega
  rcases possible with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact base_eleven
  · exact figure_three₁
  · exact figure_three₂
  · exact base_thirteen
  · exact transpose_tiling (stack_tiling seven_by_thirteen seven_by_thirteen)
  · exact grid 2 (by decide) (Or.inl rfl) 7 7

private theorem tileable_from_ten (h w : ℕ) (hh : 10 ≤ h) (hw : 10 ≤ w) :
    SquareTileable allow235 h w := by
  generalize measure : h + w = n
  induction n using Nat.strongRecOn generalizing h w with
  | ind n ih =>
    by_cases hlarge : 16 ≤ h
    · have hs : h - 6 + 6 = h := by omega
      simpa [hs] using stack_tiling
        (ih (h - 6 + w) (by omega) (h - 6) w (by omega) hw rfl) (six_high w (by omega))
    by_cases wlarge : 16 ≤ w
    · have hs : w - 6 + 6 = w := by omega
      simpa [hs] using append_tiling
        (ih (h + (w - 6)) (by omega) h (w - 6) hh (by omega) rfl)
        (transpose_tiling (six_high h (by omega)))
    by_cases horder : h ≤ w
    · exact small_upper hh (by omega) hw (by omega) horder
    exact transpose_tiling (small_upper hw (by omega) hh (by omega) (by omega))

private theorem vertical_separation {h w : ℕ} {tiles : Finset SquareTile} {a b : SquareTile}
    (tiling : SquareTiling h w tiles) (ha : a ∈ tiles) (hb : b ∈ tiles) (hne : a ≠ b)
    {x : ℝ} (hxa : a.left ≤ x ∧ x < a.left + a.side)
    (hxb : b.left ≤ x ∧ x < b.left + b.side) :
    a.bottom + a.side ≤ b.bottom ∨ b.bottom + b.side ≤ a.bottom := by
  by_contra! hoverlap
  obtain ⟨has, hal, hab, haw, hah⟩ := tiling.1 a ha
  obtain ⟨hbs, hbl, hbb, hbw, hbh⟩ := tiling.1 b hb
  let y := max a.bottom b.bottom
  have haSide : (0 : ℝ) < a.side := by exact_mod_cast has
  have hbSide : (0 : ℝ) < b.side := by exact_mod_cast hbs
  have hyA : y < a.bottom + a.side := max_lt (by linarith) hoverlap.1
  have hyB : y < b.bottom + b.side := max_lt hoverlap.2 (by linarith)
  obtain ⟨c, _, hunique⟩ := tiling.2 x y
    (hal.trans hxa.1) (hxa.2.trans_le haw)
    (hab.trans (le_max_left _ _)) (hyA.trans_le hah)
  have hac := hunique a ⟨ha, hxa.1, hxa.2, le_max_left _ _, hyA⟩
  have hbc := hunique b ⟨hb, hxb.1, hxb.2, le_max_right _ _, hyB⟩
  exact hne (hac.trans hbc.symm)

private theorem narrow_excludes_seven :
    ∀ h w : ℕ, h ≤ 8 → h ≠ 7 →
      ∀ tiles : Finset SquareTile, SquareTiling h w tiles →
        (∀ t ∈ tiles, 2 ≤ t.side) → ∀ t ∈ tiles, t.side ≠ 7 := by
  intro h w hh hn tiles htiling hmin a ha hSeven
  obtain ⟨_, hal, hab, haw, hah⟩ := htiling.1 a ha
  have ha7 : (a.side : ℝ) = 7 := by exact_mod_cast hSeven
  have hreal : (7 : ℝ) ≤ h := by linarith
  have hnat : 7 ≤ h := by exact_mod_cast hreal
  have h8 : h = 8 := by omega
  subst h
  norm_num at hah
  have hleft : a.left < (w : ℝ) := by linarith
  have hxa : a.left ≤ a.left ∧ a.left < a.left + a.side :=
    ⟨le_rfl, by linarith⟩
  by_cases hbelow : 0 < a.bottom
  · obtain ⟨b, ⟨hb, hbx₁, hbx₂, hby₁, hby₂⟩, _⟩ :=
      htiling.2 a.left 0 hal hleft le_rfl (by norm_num)
    have hne : a ≠ b := fun heq => by rw [← heq] at hby₁; linarith
    obtain ⟨_, _, hbb, _, hbh⟩ := htiling.1 b hb
    norm_num at hbh
    have hb2 : (2 : ℝ) ≤ b.side := by exact_mod_cast hmin b hb
    rcases vertical_separation htiling ha hb hne hxa ⟨hbx₁, hbx₂⟩ with hord | hord
    · linarith
    · linarith
  · have haBottom : a.bottom = 0 := by linarith
    obtain ⟨b, ⟨hb, hbx₁, hbx₂, hby₁, hby₂⟩, _⟩ :=
      htiling.2 a.left 7 hal hleft (by norm_num) (by norm_num)
    have hne : a ≠ b := fun heq => by rw [← heq] at hby₂; linarith
    obtain ⟨_, _, hbb, _, hbh⟩ := htiling.1 b hb
    norm_num at hbh
    have hb2 : (2 : ℝ) ≤ b.side := by exact_mod_cast hmin b hb
    rcases vertical_separation htiling ha hb hne hxa ⟨hbx₁, hbx₂⟩ with hord | hord
    · linarith
    · linarith

private def memberThree (a b c n : ℕ) : Prop :=
  ∃ i j k : ℕ, n = a * i + b * j + c * k

private def boundedThree (a b c n limit : ℕ) : Prop :=
  ∃ i j k : Fin limit, n = a * i.val + b * j.val + c * k.val

private instance (a b c n limit : ℕ) : Decidable (boundedThree a b c n limit) := by
  unfold boundedThree
  infer_instance

private theorem boundedSeven_plain {n : ℕ} (hn : n < 28) :
    memberThree 6 10 13 n ↔ boundedThree 6 10 13 n 5 := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, h⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨i.val, j.val, k.val, h⟩

private theorem boundedSeven_allowed {n : ℕ} (hn : n < 28) :
    memberThree 6 7 10 n ↔ boundedThree 6 7 10 n 5 := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, h⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨i.val, j.val, k.val, h⟩

private theorem boundedNine_plain {n : ℕ} (hn : n < 18) :
    (∃ i j : ℕ, n = 3 * i + 10 * j) ↔ boundedThree 3 10 18 n 6 := by
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, 0, by simpa using h⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨i.val, j.val, by omega⟩

private theorem boundedNine_allowed {n : ℕ} (hn : n < 18) :
    memberThree 3 10 14 n ↔ boundedThree 3 10 14 n 6 := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, h⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨i.val, j.val, k.val, h⟩

private theorem seven_large {n : ℕ} (hn : 28 ≤ n) : memberThree 6 10 13 n := by
  have cases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases cases with h | h | h | h | h | h
  · exact ⟨n / 6, 0, 0, by omega⟩
  · exact ⟨(n - 13) / 6, 0, 1, by omega⟩
  · exact ⟨(n - 20) / 6, 2, 0, by omega⟩
  · exact ⟨(n - 33) / 6, 2, 1, by omega⟩
  · exact ⟨(n - 10) / 6, 1, 0, by omega⟩
  · exact ⟨(n - 23) / 6, 1, 1, by omega⟩

private theorem nine_large {n : ℕ} (hn : 18 ≤ n) : ∃ i j : ℕ, n = 3 * i + 10 * j := by
  have cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases with h | h | h
  · exact ⟨n / 3, 0, by omega⟩
  · exact ⟨(n - 10) / 3, 1, by omega⟩
  · exact ⟨(n - 20) / 3, 2, by omega⟩

private theorem seven_small (n : Fin 28) :
    (boundedThree 6 7 10 n.val 5 ∧ ¬ boundedThree 6 10 13 n.val 5) ↔
      n.val = 7 ∨ n.val = 14 ∨ n.val = 17 ∨ n.val = 21 ∨ n.val = 27 := by
  revert n
  decide +kernel

private theorem nine_small (n : Fin 18) :
    (boundedThree 3 10 14 n.val 6 ∧ ¬ boundedThree 3 10 18 n.val 6) ↔
      n.val = 14 ∨ n.val = 17 := by
  revert n
  decide +kernel

private theorem seven_width_exceptions (n : ℕ) :
    (memberThree 6 7 10 n ∧ ¬ memberThree 6 10 13 n) ↔
      n = 7 ∨ n = 14 ∨ n = 17 ∨ n = 21 ∨ n = 27 := by
  by_cases h : n < 28
  · rw [boundedSeven_plain h, boundedSeven_allowed h]
    exact seven_small ⟨n, h⟩
  constructor
  · rintro ⟨_, hnot⟩
    exact (hnot (seven_large (by omega))).elim
  · intro hx
    omega

private theorem nine_width_exceptions (n : ℕ) :
    (memberThree 3 10 14 n ∧ ¬ (∃ i j : ℕ, n = 3 * i + 10 * j)) ↔
      n = 14 ∨ n = 17 := by
  by_cases h : n < 18
  · rw [boundedNine_plain h, boundedNine_allowed h]
    exact nine_small ⟨n, h⟩
  constructor
  · rintro ⟨_, hnot⟩
    exact (hnot (nine_large (by omega))).elim
  · intro hx
    omega

private def translateWithin (outer : SquareTile) : SquareTile ↪ SquareTile where
  toFun t := ⟨outer.left + t.left, outer.bottom + t.bottom, t.side⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨h₁, h₂, h₃⟩ := SquareTile.mk.inj h
    exact (SquareTile.mk.injEq ..).mpr ⟨add_left_cancel h₁, add_left_cancel h₂, h₃⟩

private theorem translate_cover (a b : SquareTile) (x y : ℝ) :
    (translateWithin a b).covers x y ↔ b.covers (x - a.left) (y - a.bottom) := by
  change (a.left + b.left ≤ x ∧ x < a.left + b.left + b.side ∧
      a.bottom + b.bottom ≤ y ∧ y < a.bottom + b.bottom + b.side) ↔
    (b.left ≤ x - a.left ∧ x - a.left < b.left + b.side ∧
      b.bottom ≤ y - a.bottom ∧ y - a.bottom < b.bottom + b.side)
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem refine_squares {h w : ℕ} {outer : Finset SquareTile} {allow : ℕ → Prop}
    (ht : SquareTiling h w outer) (replacements : ∀ a ∈ outer, SquareTileable allow a.side a.side) :
    SquareTileable allow h w := by
  classical
  have choice (a : outer) : SquareTileable allow a.val.side a.val.side := replacements a a.property
  choose inside hb hal using choice
  let S := outer.attach.biUnion fun a => (inside a).map (translateWithin a.val)
  have inS (t : SquareTile) : t ∈ S ↔
      ∃ a : outer, ∃ b ∈ inside a, translateWithin a.val b = t := by
    simp [S]
  have toOuter (a : outer) (b : SquareTile) (hm : b ∈ inside a) (x y : ℝ)
      (hcov : (translateWithin a.val b).covers x y) : a.val.covers x y := by
    obtain ⟨_, bl, bb, br, bt⟩ := (hb a).1 b hm
    obtain ⟨hx, hu, hy, hv⟩ := (translate_cover a.val b x y).1 hcov
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro t hm
    obtain ⟨a, b, hbMem, rfl⟩ := (inS t).1 hm
    obtain ⟨_, al, ab, ar, atTop⟩ := ht.1 a.val a.property
    obtain ⟨bp, bl, bb, br, bt⟩ := (hb a).1 b hbMem
    change 0 < b.side ∧ 0 ≤ a.val.left + b.left ∧ 0 ≤ a.val.bottom + b.bottom ∧
      a.val.left + b.left + b.side ≤ w ∧ a.val.bottom + b.bottom + b.side ≤ h
    exact ⟨bp, by linarith, by linarith, by linarith, by linarith⟩
  · intro x y hx hright hy htop
    obtain ⟨a, ⟨ha, hac⟩, uniqA⟩ := ht.2 x y hx hright hy htop
    let outerTile : outer := ⟨a, ha⟩
    obtain ⟨b, ⟨hbMem, hbc⟩, uniqB⟩ := (hb outerTile).2
      (x - a.left) (y - a.bottom)
      (by linarith [hac.1]) (by linarith [hac.2.1])
      (by linarith [hac.2.2.1]) (by linarith [hac.2.2.2])
    refine ⟨translateWithin a b, ⟨(inS _).2 ⟨outerTile, b, hbMem, rfl⟩,
      (translate_cover _ _ _ _).2 hbc⟩, ?_⟩
    rintro t ⟨hm, htc⟩
    obtain ⟨a', b', hbMem', rfl⟩ := (inS t).1 hm
    have he : a' = outerTile := Subtype.ext (uniqA a'.val ⟨a'.property, toOuter a' b' hbMem' x y htc⟩)
    subst a'
    exact congrArg (translateWithin a) (uniqB b' ⟨hbMem', (translate_cover _ _ _ _).1 htc⟩)
  · intro t hm
    obtain ⟨a, b, hbMem, rfl⟩ := (inS t).1 hm
    exact hal a b hbMem

private theorem permits235 {s : ℕ} (h : allow235 s) : 2 ≤ s ∧ s ≠ 7 := by
  rcases h with e | e | e <;> omega

private theorem permits2357 {s : ℕ} (h : allow2357 s) : 2 ≤ s := by
  rcases h with ((e | e | e) | e) <;> omega

private theorem allow235_exact {h w : ℕ} :
    SquareTileable (fun s => 2 ≤ s ∧ s ≠ 7) h w ↔ SquareTileable allow235 h w := by
  constructor
  · rintro ⟨tiles, ht, hallow⟩
    exact refine_squares ht (fun t hm => square_refining t.side (hallow t hm).1 (hallow t hm).2)
  · rintro ⟨tiles, ht, hallow⟩
    exact ⟨tiles, ht, fun t hm => permits235 (hallow t hm)⟩

private theorem allow2357_exact {h w : ℕ} :
    SquareTileable (fun s => 2 ≤ s) h w ↔ SquareTileable allow2357 h w := by
  constructor
  · rintro ⟨tiles, ht, hallow⟩
    apply refine_squares ht
    intro t hm
    by_cases eq : t.side = 7
    · rw [eq]
      exact one_column 7 1 (by decide) (Or.inr rfl)
    · exact weaken_allow (square_refining t.side (hallow t hm) eq)
  · rintro ⟨tiles, ht, hallow⟩
    exact ⟨tiles, ht, fun t hm => permits2357 (hallow t hm)⟩

private theorem requires_exact {h w : ℕ} :
    needsSevenTile h w ↔ SquareTileable allow2357 h w ∧ ¬ SquareTileable allow235 h w := by
  unfold needsSevenTile
  rw [allow235_exact, allow2357_exact]

theorem wishpool_solution : wishpool_target_prop := by
  intro h w hpos horder
  by_cases h7 : h = 7
  · subst h
    rw [requires_exact]
    have hplain : SquareTileable allow235 7 w ↔ memberThree 6 10 13 w :=
      ⟨seven_necessary_plain, seven_construct_plain⟩
    have hall : SquareTileable allow2357 7 w ↔ memberThree 6 7 10 w :=
      ⟨seven_necessary_with_seven, seven_construct_with_seven⟩
    simpa [hplain, hall] using seven_width_exceptions w
  by_cases h9 : h = 9
  · subst h
    rw [requires_exact]
    have hplain : SquareTileable allow235 9 w ↔ (∃ i j : ℕ, w = 3 * i + 10 * j) :=
      ⟨needs_width_without_seven, nine_width_construct_without_seven⟩
    have hall : SquareTileable allow2357 9 w ↔ memberThree 3 10 14 w :=
      ⟨needs_width_with_seven, nine_width_construct_with_seven⟩
    simpa [hplain, hall] using nine_width_exceptions w
  have hnot : ¬ needsSevenTile h w := by
    intro hn
    by_cases hlarge : 10 ≤ h
    · exact hn.2 (allow235_exact.mpr (tileable_from_ten h w hlarge (hlarge.trans horder)))
    · obtain ⟨tiles, ht, hmin⟩ := hn.1
      have hsmall : h ≤ 8 := by omega
      have hex := narrow_excludes_seven h w hsmall h7 tiles ht hmin
      exact hn.2 ⟨tiles, ht, fun t hm => ⟨hmin t hm, hex t hm⟩⟩
  simp [hnot, h7, h9]
