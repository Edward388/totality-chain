/-
  lib/acc/AccSymAndManyLite.lean — T46 shared library, P vs NP cell 5' (round 517, for window 5's chain 3). Light copy
  (imports only AccSymAndLite, hence lib.ModN) of the strong SYM_m o AND bound: copied from AccBitInj, AccPairAbsC,
  AccPairAbsBC, AccPairAndSplit, AccPairManyCount. Main statement: dep_symand_many — with m * 2^j < 2^B for j < D,
  a top T((sum_u c_u [AND_u]) mod m) over literal ANDs computing fkM B has k*(k*D) <= k*D + sum_u t_u^2.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymAndLite
namespace LibAccSymAndManyLite
set_option autoImplicit false
open LibMod
open LibAccSymAndLite

def bitN : Nat → Nat → Bool
  | 0, i => Nat.beq (md 2 i) 1
  | s + 1, i => bitN s (dv 2 i)

theorem dv2_lt (B i : Nat) (h : i < Nat.pow 2 B * 2) : dv 2 i < Nat.pow 2 B := by
  match Nat.lt_or_ge (dv 2 i) (Nat.pow 2 B) with
  | .inl l => exact l
  | .inr g =>
    exfalso
    have e := spec 2 i
    have h1 : 2 * Nat.pow 2 B ≤ 2 * dv 2 i := Nat.mul_le_mul_left 2 g
    have h2 : 2 * dv 2 i ≤ i := by
      have := Nat.le_add_right (2 * dv 2 i) (md 2 i)
      rw [← e] at this; exact this
    have h3 : Nat.pow 2 B * 2 ≤ i := by
      rw [Nat.mul_comm]; exact Nat.le_trans h1 h2
    exact Nat.lt_irrefl i (Nat.lt_of_lt_of_le h h3)

theorem bit01 (a a' : Nat) (ha : a < 2) (ha' : a' < 2) (h : Nat.beq a 1 = Nat.beq a' 1) : a = a' := by
  match a, a', ha, ha' with
  | 0, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 0, 1, _, _ => exact Bool.noConfusion h
  | 1, 0, _, _ => exact Bool.noConfusion h
  | k + 2, _, hk, _ => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  | 0, k + 2, _, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  | 1, k + 2, _, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 2 k))

/-- **Equal low B bits and both below 2^B give equal numbers.** -/
theorem bit_inj : ∀ B i i', i < Nat.pow 2 B → i' < Nat.pow 2 B → (∀ s, s < B → bitN s i = bitN s i') → i = i'
  | 0, i, i', h, h', _ => by
    have a : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le i)
    have b : i' = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h') (Nat.zero_le i')
    rw [a, b]
  | B + 1, i, i', h, h', hs => by
    have m0 : md 2 i = md 2 i' :=
      bit01 _ _ (md_lt (by decide) i) (md_lt (by decide) i') (hs 0 (Nat.zero_lt_succ B))
    have d0 : dv 2 i = dv 2 i' :=
      bit_inj B (dv 2 i) (dv 2 i') (dv2_lt B i h) (dv2_lt B i' h') (fun s hsB => hs (s + 1) (Nat.succ_lt_succ hsB))
    rw [spec 2 i, spec 2 i', m0, d0]

def jR (isA : Nat → Bool) : Nat → Nat
  | 0 => 0
  | g + 1 => jR isA g + cond (isA g) 0 1

def cls (m : Nat) (isA : Nat → Bool) (al : Nat → (Nat → Bool) → Bool) (a0 : Nat) (y : Nat → Bool) : Nat → Nat
  | 0 => a0
  | g + 1 => cond (isA g) (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y))

theorem blt_f {L t : Nat} (h : L ≤ t) : Nat.blt t L = false := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd]; exact blt_ge L d

theorem ip_unit_r (y : Nat → Bool) (s : Nat) : ∀ N, ipB y (fun t => Nat.beq t s) N = (Nat.blt s N && y s)
  | 0 => by
    show false = (Nat.blt s 0 && y s)
    rw [blt_f (Nat.zero_le s)]; rfl
  | N + 1 => by
    show xor (ipB y (fun t => Nat.beq t s) N) (y N && Nat.beq N s) = (Nat.blt s (N + 1) && y s)
    rw [ip_unit_r y s N]
    match Nat.lt_or_ge s N with
    | .inl l =>
      rw [blt_lt l, blt_lt (Nat.lt_succ_of_lt l), beq_ne (Nat.ne_of_gt l)]
      cases y s <;> cases y N <;> rfl
    | .inr g =>
      match Nat.lt_or_ge s (N + 1) with
      | .inl l2 =>
        have e : s = N := Nat.le_antisymm (Nat.le_of_lt_succ l2) g
        rw [blt_f g, blt_lt l2, ← e, LibMod.beq_self]
        cases y s <;> rfl
      | .inr g2 =>
        have n1 : N ≠ s := fun e => Nat.lt_irrefl s (Nat.lt_of_lt_of_le (e ▸ Nat.lt_succ_self N) g2)
        rw [blt_f g, blt_f g2, beq_ne n1]
        cases y N <;> rfl

theorem ind_lt2 (b : Bool) : ind b < 2 := by cases b <;> decide

theorem two_inj (a a' : Nat) (x x' : Bool) (h : 2 * a + ind x = 2 * a' + ind x') : a = a' ∧ x = x' := by
  have u := div_unique a a' (ind x) (ind x') (ind_lt2 x) (ind_lt2 x') h
  refine ⟨u.1, ?_⟩
  cases x <;> cases x'
  · rfl
  · exact absurd u.2 (by decide)
  · exact absurd u.2 (by decide)
  · rfl

theorem cls_lt (m : Nat) (isA : Nat → Bool) (al : Nat → (Nat → Bool) → Bool) (a0 : Nat) (y : Nat → Bool)
    (h0 : a0 < m) : ∀ g, cls m isA al a0 y g < m * Nat.pow 2 (jR isA g)
  | 0 => by show a0 < m * 1; rw [Nat.mul_one]; exact h0
  | g + 1 => by
    have ih := cls_lt m isA al a0 y h0 g
    have ej : ∀ b : Bool, isA g = b → jR isA (g + 1) = jR isA g + cond b 0 1 := fun b hb => by
      show jR isA g + cond (isA g) 0 1 = _; rw [hb]
    have ec : ∀ b : Bool, isA g = b → cls m isA al a0 y (g + 1)
        = cond b (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y)) := fun b hb => by
      show cond (isA g) _ _ = _; rw [hb]
    cases e : isA g
    · rw [ej false e, ec false e]
      show 2 * cls m isA al a0 y g + ind (al g y) < m * Nat.pow 2 (jR isA g + 1)
      have p : m * Nat.pow 2 (jR isA g + 1) = 2 * (m * Nat.pow 2 (jR isA g)) := by
        show m * (Nat.pow 2 (jR isA g) * 2) = 2 * (m * Nat.pow 2 (jR isA g))
        generalize Nat.pow 2 (jR isA g) = P
        lib_nat
      rw [p]
      have q : 2 * cls m isA al a0 y g + 2 ≤ 2 * (m * Nat.pow 2 (jR isA g)) := by
        exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt ih)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ind_lt2 _) _) q
    · rw [ej true e, ec true e]
      exact ih

theorem cls_inj (m : Nat) (isA : Nat → Bool) (al : Nat → (Nat → Bool) → Bool) (a0 a0' : Nat) (y y' : Nat → Bool) :
    ∀ g, cls m isA al a0 y g = cls m isA al a0' y' g → a0 = a0' ∧ ∀ t, t < g → isA t = false → al t y = al t y'
  | 0, h => ⟨h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | g + 1, h => by
    cases e : isA g
    · have h' : 2 * cls m isA al a0 y g + ind (al g y) = 2 * cls m isA al a0' y' g + ind (al g y') := by
        have w : cond (isA g) (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y))
            = cond (isA g) (cls m isA al a0' y' g) (2 * cls m isA al a0' y' g + ind (al g y')) := h
        rw [e] at w; exact w
      have u := two_inj _ _ _ _ h'
      have ih := cls_inj m isA al a0 a0' y y' g u.1
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et]; exact u.2
    · have h' : cls m isA al a0 y g = cls m isA al a0' y' g := by
        have w : cond (isA g) (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y))
            = cond (isA g) (cls m isA al a0' y' g) (2 * cls m isA al a0' y' g + ind (al g y')) := h
        rw [e] at w; exact w
      have ih := cls_inj m isA al a0 a0' y y' g h'
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et, e] at hA; exact Bool.noConfusion hA

/-- **Gates seeing both blocks are needed: m * 2^j >= 2^L, j counting gates that ignore neither block.** -/
theorem pair_absBC (m L : Nat) (hpos : 0 < m) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat)
    (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat) (T : Nat → Bool) (isA isB : Nat → Bool)
    (al : Nat → (Nat → Bool) → Bool) (V : Nat → Bool → (Nat → Bool) → Nat)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool, md m (G g (E w z)) = md m (G g (E w z')))
    (hB : ∀ g, g < r → isB g = true → ∀ w w' z : Nat → Bool, md m (G g (E w z)) = md m (G g (E w' z)))
    (hC : ∀ g, g < r → isA g = false → isB g = false → ∀ w z : Nat → Bool, md m (G g (E w z)) = V g (al g w) z)
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L)
    (hL : m * Nat.pow 2 (jR (fun g => isA g || isB g) r) < Nat.pow 2 L) : False := by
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
  let M := m * Nat.pow 2 (jR (fun g => isA g || isB g) r)
  let c : Nat → Nat := fun i => cls m (fun g => isA g || isB g) al (md m (As (Y i))) (Y i) r
  obtain ⟨i, i', hii, hiM, heq⟩ := php_eq M c (fun i _ => cls_lt m (fun g => isA g || isB g) al _ (Y i) (md_lt hpos _) r)
  have ci := cls_inj m (fun g => isA g || isB g) al _ _ (Y i) (Y i') r heq
  have rows : ∀ z : Nat → Bool, ipB (Y i) z L = ipB (Y i') z L := by
    intro z
    have rr : Rs (Y i) z = Rs (Y i') z := by
      apply gsum_congr
      intro g hg
      cases ha : isA g
      · show h g (md m (G g (E (Y i) z))) = h g (md m (G g (E (Y i') z)))
        cases hb : isB g
        · have hs : (isA g || isB g) = false := by rw [ha, hb]; rfl
          rw [hC g hg ha hb (Y i) z, hC g hg ha hb (Y i') z, ci.2 g hg hs]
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

def litOK (P Q : Nat → Bool) (v : Bool) (j : Nat) : Bool := (!P j || v) && (!Q j || !v)

def AY (P Q : Nat → Bool) (B b : Nat) (y : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => AY P Q B b y j && (!blkM B b j || litOK P Q (y (md B j)) j)

def AZ (P Q : Nat → Bool) (B b c : Nat) (z : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => AZ P Q B b c z j && (blkM B b j || !blkM B c j || litOK P Q (z (md B j)) j)

def A0 (P Q : Nat → Bool) (B b c : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => A0 P Q B b c j && (blkM B b j || blkM B c j || litOK P Q false j)

theorem step_split (p q bb bc yv zv : Bool) (h : (bb && bc) = false) :
    ((!p || cond bb yv (bc && zv)) && (!q || !cond bb yv (bc && zv)))
      = (((!bb || ((!p || yv) && (!q || !yv))) && (bb || !bc || ((!p || zv) && (!q || !zv))))
        && (bb || bc || ((!p || false) && (!q || !false)))) := by
  cases bb <;> cases bc <;> cases p <;> cases q <;> cases yv <;> cases zv <;> first | rfl | exact Bool.noConfusion h

theorem mix (a1 a2 a3 l w1 w2 w3 : Bool) (h : l = ((w1 && w2) && w3)) :
    (((a1 && a2) && a3) && l) = (((a1 && w1) && (a2 && w2)) && (a3 && w3)) := by
  rw [h]; cases a1 <;> cases a2 <;> cases a3 <;> cases w1 <;> cases w2 <;> cases w3 <;> rfl

theorem andL_succ (P Q : Nat → Bool) (x : Nat → Bool) (n : Nat) :
    andL P Q x (n + 1) = (andL P Q x n && litOK P Q (x n) n) := by
  show (andL P Q x n && (!P n || x n) && (!Q n || !x n)) = (andL P Q x n && ((!P n || x n) && (!Q n || !x n)))
  cases andL P Q x n <;> cases P n <;> cases Q n <;> cases x n <;> rfl

theorem and_split (P Q : Nat → Bool) (B b c : Nat) (hbc : b ≠ c) (y z : Nat → Bool) :
    ∀ n, andL P Q (embM B b c y z) n = ((AY P Q B b y n && AZ P Q B b c z n) && A0 P Q B b c n)
  | 0 => rfl
  | n + 1 => by
    have hb : (blkM B b n && blkM B c n) = false := by
      cases e1 : blkM B b n
      · rfl
      · cases e2 : blkM B c n
        · rfl
        · exact absurd ((LibMod.beq_true e1).symm.trans (LibMod.beq_true e2)) hbc
    have st : litOK P Q (embM B b c y z n) n = (((!blkM B b n || litOK P Q (y (md B n)) n)
        && (blkM B b n || !blkM B c n || litOK P Q (z (md B n)) n)) && (blkM B b n || blkM B c n || litOK P Q false n)) :=
      step_split (P n) (Q n) (blkM B b n) (blkM B c n) (y (md B n)) (z (md B n)) hb
    rw [andL_succ, and_split P Q B b c hbc y z n]
    exact mix _ _ _ _ _ _ _ st

/-- **Each block pair needs about B - log2 m ANDs touching both blocks: 2^B <= m * 2^j.** -/
theorem pair_many (m B : Nat) (hpos : 0 < m) (n U k : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM B x k) (b c : Nat) (hbc : b < c) (hck : c < k) :
    Nat.pow 2 B ≤ m * Nat.pow 2 (jR (fun u => !touchL B n (P u) (Q u) c || !touchL B n (P u) (Q u) b) U) := by
  match Nat.lt_or_ge (m * Nat.pow 2 (jR (fun u => !touchL B n (P u) (Q u) c || !touchL B n (P u) (Q u) b) U)) (Nat.pow 2 B) with
  | .inr g => exact g
  | .inl hL =>
    exfalso
    exact pair_absBC m B hpos (embM B b c) U (fun u x => ind (andL (P u) (Q u) x n)) (fun u v => cf u * v) T
      (fun u => !touchL B n (P u) (Q u) c) (fun u => !touchL B n (P u) (Q u) b)
      (fun u => fun y => AY (P u) (Q u) B b y n)
      (fun u a z => md m (ind ((a && AZ (P u) (Q u) B b c z n) && A0 (P u) (Q u) B b c n)))
      (fun u _ ha w z z' => by
        cases e : touchL B n (P u) (Q u) c
        · rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) c e j hj (emb_diffA B b c w z z' j hne))]
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun u _ hb w w' z => by
        cases e : touchL B n (P u) (Q u) b
        · rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) b e j hj (emb_diffB B b c w w' z j hne))]
        · rw [e] at hb; exact Bool.noConfusion hb)
      (fun u _ _ _ w z => by
        show md m (ind (andL (P u) (Q u) (embM B b c w z) n)) = _
        rw [and_split (P u) (Q u) B b c (Nat.ne_of_lt hbc) w z n])
      (fun y z => (hC _).trans (fk_embM B k b c hbc hck y z))
      hL

theorem one_le_pairD (k r D : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => ind (T g b && T g c)) r) (b c : Nat) (hb : b < k) (hc : c < k) :
    D ≤ D * ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r := by
  cases q : Nat.beq b c
  · exact Nat.le_trans (h b c hb hc (fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q)) (Nat.le_add_left _ _)
  · show D ≤ D * 1 + _
    rw [Nat.mul_one]; exact Nat.le_add_right D _

/-- **Weighted pair counting.** -/
theorem pair_countD (k r D : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => ind (T g b && T g c)) r) :
    k * (k * D) ≤ k * D + gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
  have s1 : gsum (fun _ => gsum (fun _ => D) k) k ≤
      gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k :=
    gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => one_le_pairD k r D T h b c hb hc))
  have c1 : gsum (fun _ => gsum (fun _ => D) k) k = k * (k * D) := by
    rw [gsum_const D k, gsum_const]
  have s2 : gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k := by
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
  have s4 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
    have i1 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
        = gsum (fun b => gsum (fun g => gsum (fun c => ind (T g b && T g c)) k) r) k := by
      apply gsum_congr
      intro b _
      exact gsum_swap (fun c g => ind (T g b && T g c)) r k
    rw [i1, gsum_swap (fun b g => gsum (fun c => ind (T g b && T g c)) k) r k]
    apply gsum_congr
    intro g _
    exact sq_sum k (T g)
  rw [c1, s2, s4] at s1
  exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)

theorem jR_ind (p q : Nat → Bool) : ∀ U, jR (fun u => !p u || !q u) U = gsum (fun u => ind (q u && p u)) U
  | 0 => rfl
  | U + 1 => by
    show jR (fun u => !p u || !q u) U + cond (!p U || !q U) 0 1 = gsum (fun u => ind (q u && p u)) U + ind (q U && p U)
    rw [jR_ind p q U]
    cases p U <;> cases q U <;> rfl

theorem and_comm_ind (a b : Bool) : ind (a && b) = ind (b && a) := by cases a <;> cases b <;> rfl

/-- **SYM_m o AND for fkM B: about (B - log2 m) ANDs per block pair.** -/
theorem dep_symand_many (m B : Nat) (hpos : 0 < m) (n U k D : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM B x k)
    (hD : ∀ j, j < D → m * Nat.pow 2 j < Nat.pow 2 B) :
    k * (k * D) ≤ k * D + gsum (fun u => gsum (fun b => ind (touchL B n (P u) (Q u) b)) k
      * gsum (fun b => ind (touchL B n (P u) (Q u) b)) k) U := by
  have many : ∀ b c, b < c → c < k → D ≤ gsum (fun u => ind (touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c)) U := by
    intro b c hbc hck
    have p := pair_many m B hpos n U k P Q cf T hC b c hbc hck
    rw [jR_ind] at p
    match Nat.lt_or_ge (gsum (fun u => ind (touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c)) U) D with
    | .inr g => exact g
    | .inl l => exact absurd p (Nat.not_le_of_gt (hD _ l))
  apply pair_countD k U D (fun u b => touchL B n (P u) (Q u) b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact many b c l hck
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    have w := many c b l hbk
    have e : gsum (fun u => ind (touchL B n (P u) (Q u) c && touchL B n (P u) (Q u) b)) U
        = gsum (fun u => ind (touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c)) U :=
      gsum_congr _ _ U (fun u _ => and_comm_ind _ _)
    rw [e] at w; exact w

end LibAccSymAndManyLite

#print axioms LibAccSymAndManyLite.dv2_lt
#print axioms LibAccSymAndManyLite.bit01
#print axioms LibAccSymAndManyLite.bit_inj
#print axioms LibAccSymAndManyLite.blt_f
#print axioms LibAccSymAndManyLite.ip_unit_r
#print axioms LibAccSymAndManyLite.ind_lt2
#print axioms LibAccSymAndManyLite.two_inj
#print axioms LibAccSymAndManyLite.cls_lt
#print axioms LibAccSymAndManyLite.cls_inj
#print axioms LibAccSymAndManyLite.pair_absBC
#print axioms LibAccSymAndManyLite.step_split
#print axioms LibAccSymAndManyLite.mix
#print axioms LibAccSymAndManyLite.andL_succ
#print axioms LibAccSymAndManyLite.and_split
#print axioms LibAccSymAndManyLite.pair_many
#print axioms LibAccSymAndManyLite.one_le_pairD
#print axioms LibAccSymAndManyLite.pair_countD
#print axioms LibAccSymAndManyLite.jR_ind
#print axioms LibAccSymAndManyLite.and_comm_ind
#print axioms LibAccSymAndManyLite.dep_symand_many
