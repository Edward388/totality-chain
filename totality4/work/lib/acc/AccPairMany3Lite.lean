/-
  lib/acc/AccPairMany3Lite.lean — T46 shared library, P vs NP cell 5' (round 524, for window 5's chain 3). Light copy
  (imports only AccSymAndManyLite, hence lib.ModN) of the depth-3 MOD_m block-pair bound: copied from AccMod2Affine,
  AccPairModM, AccPairModM3, AccPairManyMod, AccPairAbsV, AccPairMany3, AccPairMany3D, AccPairMany3Count.
  Main statement: dep3_many — a depth-3 MOD_m circuit C3M computing fkM B on k blocks, with m * m^j < 2^B for j < D,
  has k*(k*D) <= k*D + sum_g (1 + F_g) R_g^2.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymAndManyLite
namespace LibAccPairMany3Lite
set_option autoImplicit false
open LibMod
open LibAccSymAndLite
open LibAccSymAndManyLite

/-- Σ_{k<n} a_k·[x_k]. -/
def sw (a : Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sw a x n + cond (x n) (a n) 0

theorem md0 (m : Nat) (hm : 0 < m) : md m 0 = 0 := md_of_lt hm hm

def midM (m n r : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (x : Nat → Bool) : Nat :=
  gsum (fun j => cw g j * hb j (md m (sw (a j) x n))) r

/-- a depth-3 MOD_m circuit. -/
def C3M (m n r q : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md m (gsum (fun g => hm g (md m (midM m n r a hb cw g x))) q))

def nzM (m v : Nat) : Bool := !(Nat.beq (md m v) 0)

theorem sw_agree (m : Nat) (hpos : 0 < m) (a : Nat → Nat) (x x' : Nat → Bool) : ∀ n, (∀ j, j < n → x j ≠ x' j → md m (a j) = 0) →
    md m (sw a x n) = md m (sw a x' n)
  | 0, _ => rfl
  | n + 1, h => by
    show md m (sw a x n + cond (x n) (a n) 0) = md m (sw a x' n + cond (x' n) (a n) 0)
    have e : md m (cond (x n) (a n) 0) = md m (cond (x' n) (a n) 0) := by
      cases hx : x n <;> cases hx' : x' n
      · rfl
      · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
        show md m 0 = md m (a n); rw [z, md0 m hpos]
      · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
        show md m (a n) = md m 0; rw [z, md0 m hpos]
      · rfl
    rw [md_add hpos, sw_agree m hpos a x x' n (fun j hj => h j (Nat.lt_succ_of_lt hj)), e,
      ← md_add hpos]

theorem gsum_md (m : Nat) (hpos : 0 < m) (f f' : Nat → Nat) : ∀ r, (∀ j, j < r → md m (f j) = md m (f' j)) → md m (gsum f r) = md m (gsum f' r)
  | 0, _ => rfl
  | r + 1, h => by
    show md m (gsum f r + f r) = md m (gsum f' r + f' r)
    rw [md_add hpos, gsum_md m hpos f f' r (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h r (Nat.lt_succ_self r), ← md_add hpos]

theorem term_zero (m : Nat) (hpos : 0 < m) (cg v v' : Nat) (hz : md m cg = 0) : md m (cg * v) = md m (cg * v') := by
  rw [md_mul hpos, hz, Nat.zero_mul, md_mul hpos cg v', hz, Nat.zero_mul]

theorem nz_false (m : Nat) {v : Nat} (h : nzM m v = false) : md m v = 0 := by
  cases q : Nat.beq (md m v) 0
  · have w : (!Nat.beq (md m v) 0) = false := h
    rw [q] at w; exact Bool.noConfusion w
  · exact LibMod.beq_true q

def tB (m B n : Nat) (a : Nat → Nat) (c : Nat) : Bool := anyT (fun j => blkM B c j && nzM m (a j)) n

theorem sw_split (P : Nat → Bool) (a : Nat → Nat) (x : Nat → Bool) :
    ∀ n, sw a x n = sw (fun j => cond (P j) (a j) 0) x n + sw (fun j => cond (P j) 0 (a j)) x n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0
      = (sw (fun j => cond (P j) (a j) 0) x n + cond (x n) (cond (P n) (a n) 0) 0)
        + (sw (fun j => cond (P j) 0 (a j)) x n + cond (x n) (cond (P n) 0 (a n)) 0)
    rw [sw_split P a x n, Nat.add_add_add_comm]
    cases x n <;> cases P n
    · rfl
    · rfl
    · show _ + a n = _ + (0 + a n); rw [Nat.zero_add]
    · show _ + a n = _ + (a n + 0); rfl

theorem bne_blk (B b c j : Nat) (hbc : b ≠ c) (h : blkM B c j = true) : blkM B b j = false := by
  cases e : blkM B b j
  · rfl
  · exact absurd ((LibMod.beq_true e).symm.trans (LibMod.beq_true h)) hbc

theorem y_part (m : Nat) (hpos : 0 < m) (B n b c : Nat) (hbc : b ≠ c) (a : Nat → Nat) (y z : Nat → Bool) :
    md m (sw (fun j => cond (blkM B b j) (a j) 0) (embM B b c y z) n)
      = md m (sw (fun j => cond (blkM B b j) (a j) 0) (embM B b c y (fun _ => false)) n) :=
  sw_agree m hpos _ _ _ n (fun j _ hne => by
    show md m (cond (blkM B b j) (a j) 0) = 0
    rw [bne_blk B b c j hbc (emb_diffA B b c y z _ j hne)]
    exact md0 m hpos)

theorem z_part (m : Nat) (hpos : 0 < m) (B n b c : Nat) (a : Nat → Nat) (y z : Nat → Bool) :
    md m (sw (fun j => cond (blkM B b j) 0 (a j)) (embM B b c y z) n)
      = md m (sw (fun j => cond (blkM B b j) 0 (a j)) (embM B b c (fun _ => false) z) n) :=
  sw_agree m hpos _ _ _ n (fun j _ hne => by
    show md m (cond (blkM B b j) 0 (a j)) = 0
    rw [emb_diffB B b c y _ z j hne]
    exact md0 m hpos)

theorem ign_c (m : Nat) (hpos : 0 < m) (B n b c : Nat) (a : Nat → Nat) (ht : tB m B n a c = false) (w z z' : Nat → Bool) :
    md m (sw a (embM B b c w z) n) = md m (sw a (embM B b c w z') n) :=
  sw_agree m hpos _ _ _ n (fun j hj hne => by
    have p := anyT_false _ n ht j hj
    rw [emb_diffA B b c w z z' j hne, Bool.true_and] at p
    exact nz_false m p)

theorem ign_b (m : Nat) (hpos : 0 < m) (B n b c : Nat) (a : Nat → Nat) (ht : tB m B n a b = false) (w w' z : Nat → Bool) :
    md m (sw a (embM B b c w z) n) = md m (sw a (embM B b c w' z) n) :=
  sw_agree m hpos _ _ _ n (fun j hj hne => by
    have p := anyT_false _ n ht j hj
    rw [emb_diffB B b c w w' z j hne, Bool.true_and] at p
    exact nz_false m p)

def pq (q : Nat → Nat) (isS : Nat → Bool) : Nat → Nat
  | 0 => 1
  | g + 1 => cond (isS g) (pq q isS g) (pq q isS g * q g)

def clsV (q : Nat → Nat) (isS : Nat → Bool) (al : Nat → (Nat → Bool) → Nat) (a0 : Nat) (y : Nat → Bool) : Nat → Nat
  | 0 => a0
  | g + 1 => cond (isS g) (clsV q isS al a0 y g) (q g * clsV q isS al a0 y g + al g y)

theorem clsV_lt (m : Nat) (q : Nat → Nat) (isS : Nat → Bool) (al : Nat → (Nat → Bool) → Nat) (a0 : Nat) (y : Nat → Bool)
    (h0 : a0 < m) (hal : ∀ g, al g y < q g) : ∀ g, clsV q isS al a0 y g < m * pq q isS g
  | 0 => by show a0 < m * 1; rw [Nat.mul_one]; exact h0
  | g + 1 => by
    have ih := clsV_lt m q isS al a0 y h0 hal g
    have ej : ∀ b : Bool, isS g = b → pq q isS (g + 1) = cond b (pq q isS g) (pq q isS g * q g) := fun b hb => by
      show cond (isS g) _ _ = _; rw [hb]
    have ec : ∀ b : Bool, isS g = b → clsV q isS al a0 y (g + 1)
        = cond b (clsV q isS al a0 y g) (q g * clsV q isS al a0 y g + al g y) := fun b hb => by
      show cond (isS g) _ _ = _; rw [hb]
    cases e : isS g
    · rw [ej false e, ec false e]
      show q g * clsV q isS al a0 y g + al g y < m * (pq q isS g * q g)
      have p : m * (pq q isS g * q g) = q g * (m * pq q isS g) := by
        generalize pq q isS g = P
        generalize q g = Q
        lib_nat
      rw [p]
      have qq : q g * clsV q isS al a0 y g + q g ≤ q g * (m * pq q isS g) :=
        Nat.mul_le_mul_left (q g) (Nat.succ_le_of_lt ih)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hal g) _) qq
    · rw [ej true e, ec true e]
      exact ih

theorem clsV_inj (q : Nat → Nat) (isS : Nat → Bool) (al : Nat → (Nat → Bool) → Nat) (a0 a0' : Nat) (y y' : Nat → Bool)
    (hal : ∀ g, al g y < q g) (hal' : ∀ g, al g y' < q g) :
    ∀ g, clsV q isS al a0 y g = clsV q isS al a0' y' g → a0 = a0' ∧ ∀ t, t < g → isS t = false → al t y = al t y'
  | 0, h => ⟨h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | g + 1, h => by
    have w : cond (isS g) (clsV q isS al a0 y g) (q g * clsV q isS al a0 y g + al g y)
        = cond (isS g) (clsV q isS al a0' y' g) (q g * clsV q isS al a0' y' g + al g y') := h
    cases e : isS g
    · rw [e] at w
      have u := div_unique _ _ _ _ (hal g) (hal' g) w
      have ih := clsV_inj q isS al a0 a0' y y' hal hal' g u.1
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et]; exact u.2
    · rw [e] at w
      have ih := clsV_inj q isS al a0 a0' y y' hal hal' g w
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et, e] at hA; exact Bool.noConfusion hA

/-- **pair_absV with the read given only up to equality of codes.** -/
theorem pair_absW (m L : Nat) (q : Nat → Nat) (hpos : 0 < m) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat)
    (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat) (T : Nat → Bool) (isA isB : Nat → Bool)
    (al : Nat → (Nat → Bool) → Nat) (hal : ∀ g y, al g y < q g)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool, md m (G g (E w z)) = md m (G g (E w z')))
    (hB : ∀ g, g < r → isB g = true → ∀ w w' z : Nat → Bool, md m (G g (E w z)) = md m (G g (E w' z)))
    (hC : ∀ g, g < r → isA g = false → isB g = false → ∀ w w' z : Nat → Bool, al g w = al g w' →
      md m (G g (E w z)) = md m (G g (E w' z)))
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L)
    (hL : m * pq q (fun g => isA g || isB g) r < Nat.pow 2 L) : False := by
  let Z0 : Nat → Bool := fun _ => false
  let As : (Nat → Bool) → Nat := fun w => gsum (fun g => cond (isA g) (h g (md m (G g (E w Z0)))) 0) r
  let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
    gsum (fun g => cond (isA g) 0 (h g (md m (G g (E w z))))) r
  have key : ∀ w z : Nat → Bool, gsum (fun g => h g (md m (G g (E w z)))) r = As w + Rs w z := by
    intro w z
    show _ = gsum _ r + gsum _ r
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases ha : isA g
    · rfl
    · show h g (md m (G g (E w z))) = h g (md m (G g (E w Z0)))
      rw [hA g hg ha w z Z0]
  let Y : Nat → Nat → Bool := fun i s => bitN s i
  let M := m * pq q (fun g => isA g || isB g) r
  let c : Nat → Nat := fun i => clsV q (fun g => isA g || isB g) al (md m (As (Y i))) (Y i) r
  obtain ⟨i, i', hii, hiM, heq⟩ := php_eq M c (fun i _ => clsV_lt m q (fun g => isA g || isB g) al _ (Y i) (md_lt hpos _) (fun g => hal g (Y i)) r)
  have ci := clsV_inj q (fun g => isA g || isB g) al _ _ (Y i) (Y i') (fun g => hal g (Y i)) (fun g => hal g (Y i')) r heq
  have rows : ∀ z : Nat → Bool, ipB (Y i) z L = ipB (Y i') z L := by
    intro z
    have rr : Rs (Y i) z = Rs (Y i') z := by
      apply gsum_congr
      intro g hg
      cases ha : isA g
      · show h g (md m (G g (E (Y i) z))) = h g (md m (G g (E (Y i') z)))
        cases hb : isB g
        · have hs : (isA g || isB g) = false := by rw [ha, hb]; rfl
          rw [hC g hg ha hb (Y i) (Y i') z (ci.2 g hg hs)]
        · rw [hB g hg hb (Y i) (Y i') z]
      · rfl
    rw [← hc (Y i) z, ← hc (Y i') z, key (Y i) z, key (Y i') z, rr, md_add hpos, ci.1, ← md_add hpos]
  have hi'L : i' < Nat.pow 2 L := Nat.lt_of_le_of_lt hiM hL
  have hiL : i < Nat.pow 2 L := Nat.lt_trans hii hi'L
  have same : i = i' := bit_inj L i i' hiL hi'L (fun s hs => by
    have w := rows (fun t => Nat.beq t s)
    rw [ip_unit_r, ip_unit_r, blt_lt hs] at w
    exact w)
  exact Nat.lt_irrefl i (same ▸ hii)

/-- bottom gate j with the block-b part of its weights. -/
def botY (B b : Nat) (a : Nat → Nat) : Nat → Nat := fun t => cond (blkM B b t) (a t) 0
def botZ (B b : Nat) (a : Nat → Nat) : Nat → Nat := fun t => cond (blkM B b t) 0 (a t)

theorem bot_split (m : Nat) (hpos : 0 < m) (B n b c : Nat) (hbc : b ≠ c) (a : Nat → Nat) (w z : Nat → Bool) :
    md m (sw a (embM B b c w z) n) = md m (md m (sw (botY B b a) (embM B b c w (fun _ => false)) n)
      + md m (sw (botZ B b a) (embM B b c (fun _ => false) z) n)) := by
  rw [sw_split (fun j => blkM B b j) a _ n, md_add hpos,
    y_part m hpos B n b c hbc a w z, z_part m hpos B n b c a w z]
  rfl

section
variable (m B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat)

def a0P (w : Nat → Bool) : Nat :=
  md m (gsum (fun j => cond (tB m B n (a j) c) 0 (cw g j * hb j (md m (sw (a j) (embM B b c w (fun _ => false)) n)))) r)

def crossS (j : Nat) : Bool := !(tB m B n (a j) b && tB m B n (a j) c && nzM m (cw g j))

def alJ (j : Nat) (w : Nat → Bool) : Nat := md m (sw (botY B b (a j)) (embM B b c w (fun _ => false)) n)

def code3 (w : Nat → Bool) : Nat :=
  clsV (fun _ => m) (crossS m B n b c a cw g) (alJ m B n b c a) (a0P m B n r b c a hb cw g w) w r

def reachB : Bool := anyT (fun j => tB m B n (a j) c && nzM m (cw g j)) r
end

theorem code3_lt (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (w : Nat → Bool) :
    code3 m B n r b c a hb cw g w < m * pq (fun _ => m) (crossS m B n b c a cw g) r :=
  clsV_lt m (fun _ => m) _ _ _ w (md_lt hpos _) (fun _ => md_lt hpos _) r

theorem mid_cong (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (hbc : b ≠ c) (a hb cw : Nat → Nat → Nat) (g : Nat)
    (w w' z : Nat → Bool) (h0 : a0P m B n r b c a hb cw g w = a0P m B n r b c a hb cw g w')
    (hj : ∀ j, j < r → crossS m B n b c a cw g j = false → alJ m B n b c a j w = alJ m B n b c a j w') :
    md m (midM m n r a hb cw g (embM B b c w z)) = md m (midM m n r a hb cw g (embM B b c w' z)) := by
  have split : ∀ x : Nat → Bool, midM m n r a hb cw g x
      = gsum (fun j => cond (tB m B n (a j) c) 0 (cw g j * hb j (md m (sw (a j) x n)))) r
        + gsum (fun j => cond (tB m B n (a j) c) (cw g j * hb j (md m (sw (a j) x n))) 0) r := by
    intro x
    show gsum _ r = _
    rw [← gsum_add]
    apply gsum_congr
    intro j _
    show _ = cond (tB m B n (a j) c) 0 _ + cond (tB m B n (a j) c) _ 0
    cases tB m B n (a j) c
    · exact (Nat.add_zero _).symm
    · exact (Nat.zero_add _).symm
  have s1 : ∀ v : Nat → Bool, md m (gsum (fun j => cond (tB m B n (a j) c) 0
      (cw g j * hb j (md m (sw (a j) (embM B b c v z) n)))) r) = a0P m B n r b c a hb cw g v := by
    intro v
    show _ = md m (gsum _ r)
    apply congrArg (md m)
    apply gsum_congr
    intro j _
    cases e : tB m B n (a j) c
    · show cw g j * hb j (md m (sw (a j) (embM B b c v z) n)) = cw g j * hb j (md m (sw (a j) (embM B b c v (fun _ => false)) n))
      rw [ign_c m hpos B n b c (a j) e v z (fun _ => false)]
    · rfl
  have s2 : md m (gsum (fun j => cond (tB m B n (a j) c) (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) 0) r)
      = md m (gsum (fun j => cond (tB m B n (a j) c) (cw g j * hb j (md m (sw (a j) (embM B b c w' z) n))) 0) r) := by
    apply gsum_md m hpos _ _ r
    intro j hjr
    cases ec : tB m B n (a j) c
    · rfl
    · show md m (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) = md m (cw g j * hb j (md m (sw (a j) (embM B b c w' z) n)))
      cases eb : tB m B n (a j) b
      · rw [ign_b m hpos B n b c (a j) eb w w' z]
      · cases en : nzM m (cw g j)
        · exact term_zero m hpos _ _ _ (nz_false m en)
        · have cs : crossS m B n b c a cw g j = false := by
            show (!(tB m B n (a j) b && tB m B n (a j) c && nzM m (cw g j))) = false
            rw [eb, ec, en]; rfl
          have ej := hj j hjr cs
          rw [bot_split m hpos B n b c hbc (a j) w z, bot_split m hpos B n b c hbc (a j) w' z]
          have e1 : md m (sw (botY B b (a j)) (embM B b c w (fun _ => false)) n) = alJ m B n b c a j w := rfl
          have e2 : md m (sw (botY B b (a j)) (embM B b c w' (fun _ => false)) n) = alJ m B n b c a j w' := rfl
          rw [e1, e2, ej]
  rw [split, split, md_add hpos, md_add hpos _ (gsum _ r), s1 w, s1 w', h0, s2]

theorem midA3 (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat)
    (hr : reachB m B n r c a cw g = false) (w z z' : Nat → Bool) :
    md m (midM m n r a hb cw g (embM B b c w z)) = md m (midM m n r a hb cw g (embM B b c w z')) :=
  gsum_md m hpos _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tB m B n (a j) c
    · show md m (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) = md m (cw g j * hb j (md m (sw (a j) (embM B b c w z') n)))
      rw [ign_c m hpos B n b c (a j) ht w z z']
    · rw [ht, Bool.true_and] at p
      exact term_zero m hpos _ _ _ (nz_false m p))

theorem midB3 (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat)
    (hr : reachB m B n r b a cw g = false) (w w' z : Nat → Bool) :
    md m (midM m n r a hb cw g (embM B b c w z)) = md m (midM m n r a hb cw g (embM B b c w' z)) :=
  gsum_md m hpos _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tB m B n (a j) b
    · show md m (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) = md m (cw g j * hb j (md m (sw (a j) (embM B b c w' z) n)))
      rw [ign_b m hpos B n b c (a j) ht w w' z]
    · rw [ht, Bool.true_and] at p
      exact term_zero m hpos _ _ _ (nz_false m p))

/-- **Depth-3 MOD_m on B-bit blocks: 2^B <= m * prod over middle gates reaching both blocks of m * m^(x_g).** -/
theorem pair_many3 (m B : Nat) (hpos : 0 < m) (n r q k : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (b c : Nat) (hbc : b < c) (hck : c < k) :
    Nat.pow 2 B ≤ m * pq (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r)
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q := by
  match Nat.lt_or_ge (m * pq (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r)
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q) (Nat.pow 2 B) with
  | .inr g => exact g
  | .inl hL =>
    exfalso
    exact pair_absW m B (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r) hpos (embM B b c) q
      (fun g x => midM m n r a hb cw g x) hm T
      (fun g => !reachB m B n r c a cw g) (fun g => !reachB m B n r b a cw g)
      (fun g w => code3 m B n r b c a hb cw g w)
      (fun g w => code3_lt m hpos B n r b c a hb cw g w)
      (fun g _ ha w z z' => by
        cases e : reachB m B n r c a cw g
        · exact midA3 m hpos B n r b c a hb cw g e w z z'
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun g _ hb' w w' z => by
        cases e : reachB m B n r b a cw g
        · exact midB3 m hpos B n r b c a hb cw g e w w' z
        · rw [e] at hb'; exact Bool.noConfusion hb')
      (fun g _ _ _ w w' z he => by
        have ci := clsV_inj (fun _ => m) (crossS m B n b c a cw g) (alJ m B n b c a) _ _ w w'
          (fun _ => md_lt hpos _) (fun _ => md_lt hpos _) r he
        exact mid_cong m hpos B n r b c (Nat.ne_of_lt hbc) a hb cw g w w' z ci.1 ci.2)
      (fun y z => (hC _).trans (fk_embM B k b c hbc hck y z))
      hL



theorem pow_add' (m a : Nat) : ∀ b, Nat.pow m (a + b) = Nat.pow m a * Nat.pow m b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show Nat.pow m (a + b) * m = Nat.pow m a * (Nat.pow m b * m)
    rw [pow_add' m a b]
    generalize Nat.pow m a = P
    generalize Nat.pow m b = Q
    lib_nat

theorem pq_congr (q q' : Nat → Nat) (S : Nat → Bool) : ∀ r, (∀ g, g < r → q g = q' g) → pq q S r = pq q' S r
  | 0, _ => rfl
  | r + 1, h => by
    show cond (S r) (pq q S r) (pq q S r * q r) = cond (S r) (pq q' S r) (pq q' S r * q' r)
    rw [pq_congr q q' S r (fun g hg => h g (Nat.lt_trans hg (Nat.lt_succ_self r))), h r (Nat.lt_succ_self r)]

theorem pq_pow (m : Nat) (e : Nat → Nat) (S : Nat → Bool) :
    ∀ r, pq (fun g => Nat.pow m (e g)) S r = Nat.pow m (gsum (fun g => cond (S g) 0 (e g)) r)
  | 0 => rfl
  | r + 1 => by
    show cond (S r) (pq (fun g => Nat.pow m (e g)) S r) (pq (fun g => Nat.pow m (e g)) S r * Nat.pow m (e r))
      = Nat.pow m (gsum (fun g => cond (S g) 0 (e g)) r + cond (S r) 0 (e r))
    rw [pq_pow m e S r]
    cases S r
    · exact (pow_add' m _ _).symm
    · rfl

theorem gsum_jR (S : Nat → Bool) : ∀ r, gsum (fun g => cond (S g) 0 1) r = jR S r
  | 0 => rfl
  | r + 1 => by
    show gsum (fun g => cond (S g) 0 1) r + cond (S r) 0 1 = jR S r + cond (S r) 0 1
    rw [gsum_jR S r]

/-- **Depth-3 MOD_m, exponent form: 2^B <= m * m^N, N = sum over crossing middle gates of 1 + x_g.** -/
theorem pair_many3E (m B : Nat) (hpos : 0 < m) (n r q k : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (b c : Nat) (hbc : b < c) (hck : c < k) :
    Nat.pow 2 B ≤ m * Nat.pow m (gsum (fun g => cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0
      (jR (crossS m B n b c a cw g) r + 1)) q) := by
  have p := pair_many3 m B hpos n r q k a hb cw hm T hC b c hbc hck
  have e1 : ∀ g, m * pq (fun _ => m) (crossS m B n b c a cw g) r = Nat.pow m (jR (crossS m B n b c a cw g) r + 1) := by
    intro g
    have i1 : pq (fun _ => m) (crossS m B n b c a cw g) r = pq (fun _ => Nat.pow m 1) (crossS m B n b c a cw g) r :=
      pq_congr _ _ _ r (fun _ _ => (Nat.one_mul m).symm)
    rw [i1, pq_pow m (fun _ => 1) _ r, gsum_jR]
    exact Nat.mul_comm _ _
  have e2 : pq (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r)
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q
      = pq (fun g => Nat.pow m (jR (crossS m B n b c a cw g) r + 1))
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q :=
    pq_congr _ _ _ q (fun g _ => e1 g)
  rw [e2, pq_pow] at p
  exact p

/-- **Depth-3 MOD_m: with m * m^j < 2^B for j < D, each block pair has sum over crossing middle gates of 1 + x_g >= D.** -/
theorem pair_many3D (m B : Nat) (hpos : 0 < m) (n r q k D : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (hD : ∀ j, j < D → m * Nat.pow m j < Nat.pow 2 B)
    (b c : Nat) (hbc : b < c) (hck : c < k) :
    D ≤ gsum (fun g => cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0
      (jR (crossS m B n b c a cw g) r + 1)) q := by
  have p := pair_many3E m B hpos n r q k a hb cw hm T hC b c hbc hck
  match Nat.lt_or_ge (gsum (fun g => cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0
      (jR (crossS m B n b c a cw g) r + 1)) q) D with
  | .inr g => exact g
  | .inl l => exact absurd p (Nat.not_le_of_gt (hD _ l))



theorem one_le_pairW (k r D : Nat) (wt : Nat → Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => wt g * ind (T g b && T g c)) r) (b c : Nat) (hb : b < k) (hc : c < k) :
    D ≤ D * ind (Nat.beq b c) + gsum (fun g => wt g * ind (T g b && T g c)) r := by
  cases q : Nat.beq b c
  · exact Nat.le_trans (h b c hb hc (fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q)) (Nat.le_add_left _ _)
  · show D ≤ D * 1 + _
    rw [Nat.mul_one]; exact Nat.le_add_right D _

/-- **Pair counting with gate weights.** -/
theorem pair_countW (k r D : Nat) (wt : Nat → Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => wt g * ind (T g b && T g c)) r) :
    k * (k * D) ≤ k * D + gsum (fun g => wt g * (gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k)) r := by
  have s1 : gsum (fun _ => gsum (fun _ => D) k) k ≤
      gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => wt g * ind (T g b && T g c)) r) k) k :=
    gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => one_le_pairW k r D wt T h b c hb hc))
  have c1 : gsum (fun _ => gsum (fun _ => D) k) k = k * (k * D) := by
    rw [gsum_const D k, gsum_const]
  have s2 : gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => wt g * ind (T g b && T g c)) r) k) k
      = gsum (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => wt g * ind (T g b && T g c)) r) k) k := by
    rw [← gsum_add]
    apply gsum_congr
    intro b _
    exact gsum_add _ _ k
  have s3 : gsum (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) k ≤ k * D := by
    have w := gsum_le (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) (fun _ => D) k (fun b _ => by
      show gsum (fun c => D * ind (Nat.beq b c)) k ≤ D
      rw [gsum_mul]
      have := Nat.mul_le_mul_left D (sum_diag b k)
      rw [Nat.mul_one] at this; exact this)
    rw [gsum_const] at w
    exact w
  have s4 : gsum (fun b => gsum (fun c => gsum (fun g => wt g * ind (T g b && T g c)) r) k) k
      = gsum (fun g => wt g * (gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k)) r := by
    have i1 : gsum (fun b => gsum (fun c => gsum (fun g => wt g * ind (T g b && T g c)) r) k) k
        = gsum (fun b => gsum (fun g => gsum (fun c => wt g * ind (T g b && T g c)) k) r) k := by
      apply gsum_congr
      intro b _
      exact gsum_swap (fun c g => wt g * ind (T g b && T g c)) r k
    rw [i1, gsum_swap (fun b g => gsum (fun c => wt g * ind (T g b && T g c)) k) r k]
    apply gsum_congr
    intro g _
    show gsum (fun b => gsum (fun c => wt g * ind (T g b && T g c)) k) k = _
    have i2 : gsum (fun b => gsum (fun c => wt g * ind (T g b && T g c)) k) k
        = gsum (fun b => wt g * gsum (fun c => ind (T g b && T g c)) k) k :=
      gsum_congr _ _ k (fun b _ => gsum_mul (wt g) _ k)
    rw [i2, gsum_mul, sq_sum k (T g)]
  rw [c1, s2, s4] at s1
  exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)

theorem jR_mono (S S' : Nat → Bool) : ∀ r, (∀ j, j < r → S j = false → S' j = false) → jR S r ≤ jR S' r
  | 0, _ => Nat.le_refl 0
  | r + 1, h => by
    have ih := jR_mono S S' r (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self r)))
    show jR S r + cond (S r) 0 1 ≤ jR S' r + cond (S' r) 0 1
    cases e : S r
    · rw [h r (Nat.lt_succ_self r) e]
      exact Nat.succ_le_succ ih
    · exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem cross_nz (m B n b c : Nat) (a cw : Nat → Nat → Nat) (g j : Nat) (h : crossS m B n b c a cw g j = false) :
    (!nzM m (cw g j)) = false := by
  have h' : (!(tB m B n (a j) b && tB m B n (a j) c && nzM m (cw g j))) = false := h
  cases en : nzM m (cw g j)
  · rw [en, Bool.and_false] at h'; exact Bool.noConfusion h'
  · rfl

theorem ind_comm (x y : Bool) : ind (x && y) = ind (y && x) := by
  cases x <;> cases y <;> rfl

theorem pt3 (m B n r b c : Nat) (a cw : Nat → Nat → Nat) (g : Nat) :
    cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0 (jR (crossS m B n b c a cw g) r + 1)
      ≤ (jR (fun j => !nzM m (cw g j)) r + 1) * ind (reachB m B n r b a cw g && reachB m B n r c a cw g) := by
  cases e1 : reachB m B n r b a cw g
  · cases reachB m B n r c a cw g <;> exact Nat.zero_le _
  · cases e2 : reachB m B n r c a cw g
    · exact Nat.zero_le _
    · show jR (crossS m B n b c a cw g) r + 1 ≤ (jR (fun j => !nzM m (cw g j)) r + 1) * 1
      rw [Nat.mul_one]
      exact Nat.succ_le_succ (jR_mono _ _ r (fun j _ hj => cross_nz m B n b c a cw g j hj))

/-- **Depth-3 MOD_m for fkM B: k*(k*D) <= k*D + sum_g (1 + F_g) R_g^2.** -/
theorem dep3_many (m B : Nat) (hpos : 0 < m) (n r q k D : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (hD : ∀ j, j < D → m * Nat.pow m j < Nat.pow 2 B) :
    k * (k * D) ≤ k * D + gsum (fun g => (jR (fun j => !nzM m (cw g j)) r + 1)
      * (gsum (fun b => ind (reachB m B n r b a cw g)) k * gsum (fun b => ind (reachB m B n r b a cw g)) k)) q := by
  apply pair_countW k q D (fun g => jR (fun j => !nzM m (cw g j)) r + 1) (fun g b => reachB m B n r b a cw g)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l =>
    exact Nat.le_trans (pair_many3D m B hpos n r q k D a hb cw hm T hC hD b c l hck)
      (gsum_le _ _ q (fun g _ => pt3 m B n r b c a cw g))
  | .inr gg =>
    have l : c < b := Nat.lt_of_le_of_ne gg (fun e => hne e.symm)
    exact Nat.le_trans (pair_many3D m B hpos n r q k D a hb cw hm T hC hD c b l hbk)
      (gsum_le _ _ q (fun g _ => (Nat.le_trans (pt3 m B n r c b a cw g)
        (Nat.le_of_eq (congrArg (fun v => (jR (fun j => !nzM m (cw g j)) r + 1) * v) (ind_comm _ _))))))



end LibAccPairMany3Lite

#print axioms LibAccPairMany3Lite.md0
#print axioms LibAccPairMany3Lite.sw_agree
#print axioms LibAccPairMany3Lite.gsum_md
#print axioms LibAccPairMany3Lite.term_zero
#print axioms LibAccPairMany3Lite.nz_false
#print axioms LibAccPairMany3Lite.sw_split
#print axioms LibAccPairMany3Lite.bne_blk
#print axioms LibAccPairMany3Lite.y_part
#print axioms LibAccPairMany3Lite.z_part
#print axioms LibAccPairMany3Lite.ign_c
#print axioms LibAccPairMany3Lite.ign_b
#print axioms LibAccPairMany3Lite.clsV_lt
#print axioms LibAccPairMany3Lite.clsV_inj
#print axioms LibAccPairMany3Lite.pair_absW
#print axioms LibAccPairMany3Lite.bot_split
#print axioms LibAccPairMany3Lite.code3_lt
#print axioms LibAccPairMany3Lite.mid_cong
#print axioms LibAccPairMany3Lite.midA3
#print axioms LibAccPairMany3Lite.midB3
#print axioms LibAccPairMany3Lite.pair_many3
#print axioms LibAccPairMany3Lite.pow_add'
#print axioms LibAccPairMany3Lite.pq_congr
#print axioms LibAccPairMany3Lite.pq_pow
#print axioms LibAccPairMany3Lite.gsum_jR
#print axioms LibAccPairMany3Lite.pair_many3E
#print axioms LibAccPairMany3Lite.pair_many3D
#print axioms LibAccPairMany3Lite.one_le_pairW
#print axioms LibAccPairMany3Lite.pair_countW
#print axioms LibAccPairMany3Lite.jR_mono
#print axioms LibAccPairMany3Lite.cross_nz
#print axioms LibAccPairMany3Lite.ind_comm
#print axioms LibAccPairMany3Lite.pt3
#print axioms LibAccPairMany3Lite.dep3_many
