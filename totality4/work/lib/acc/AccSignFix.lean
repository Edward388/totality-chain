import lib.acc.AccSignDag
import lib.acc.AccKillJunta
/-
  lib/acc/AccSignFix.lean — T46 shared library, P vs NP cell 5' (round 358, walls W53/W58: fixed literals).
  Signed blocks with fixed positions. K is a list of fixed literals (j, c) (first entry for j wins: cK); the forms
  are extended by one indicator form per fixed position (ext), so equal mask sums force both masks to agree at fixed
  positions, which therefore stay outside the signed blocks and keep their fixed value c (killE). Result (lin_fix):
  an output Out that computes MOD_5 and is determined by s linear forms mod 6 on the inputs that agree with K cannot
  exist on n ≥ 4 L bits when 6^L · 6^(|K| + s) < 7^L. This is the step for circuits with AND/OR gates: fixing one
  literal per AND/OR gate kills it.
    memK, cK, ext, ext_hi, ext_lo, fib_congr, beq_shift, sw_ind, ind6, lin_fix
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSignFix
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (embB fibN)
open LibAccKillT (dv_lt)
open LibAccSignBlk (aP aN sign_kill)
open LibAccSumMask (sumM cntM)
open LibAccSegSum (sw_coef vl nthB sumM_sw cntM_sw bal6 sz5 seg_fib)
open LibAccSignLin (Ek pk E_out E_seg win_P win_N pick)
open LibAccSignDag (sign_gen SegOKA seg_okA pick_okA)

/-- is j a fixed position? -/
def memK : List (Prod Nat Bool) → Nat → Bool
  | [], _ => false
  | q :: K, j => Nat.beq q.1 j || memK K j

/-- the fixed value of j (first entry wins). -/
def cK : List (Prod Nat Bool) → Nat → Bool
  | [], _ => false
  | q :: K, j => cond (Nat.beq q.1 j) q.2 (cK K j)

/-- indicator forms of the fixed positions, then the forms A. -/
def ext : List (Prod Nat Bool) → (Nat → Nat → Nat) → Nat → Nat → Nat
  | [], A, i => A i
  | q :: _, _, 0 => fun j => cond (Nat.beq j q.1) 1 0
  | _ :: K, A, i + 1 => ext K A i

theorem ext_hi (A : Nat → Nat → Nat) (i j : Nat) : ∀ K : List (Prod Nat Bool), ext K A (K.length + i) j = A i j
  | [] => by show ext [] A (0 + i) j = A i j; rw [Nat.zero_add]; rfl
  | q :: K => by
    show ext (q :: K) A (K.length + 1 + i) j = A i j
    rw [show K.length + 1 + i = (K.length + i) + 1 by lib_nat]
    exact ext_hi A i j K

theorem ext_lo (A : Nat → Nat → Nat) (j : Nat) : ∀ K : List (Prod Nat Bool), memK K j = true →
    ∃ k, k < K.length ∧ ∀ j', ext K A k j' = cond (Nat.beq j' j) 1 0
  | [], h => nomatch h
  | q :: K, h => by
    cases hq : Nat.beq q.1 j
    · have h' : memK K j = true := by
        have t : (Nat.beq q.1 j || memK K j) = true := h
        rw [hq] at t; exact t
      match ext_lo A j K h' with
      | ⟨k, hk, he⟩ => exact ⟨k + 1, Nat.succ_lt_succ hk, fun j' => he j'⟩
    · have e : q.1 = j := beq_true hq
      exact ⟨0, Nat.succ_pos _, fun j' => by show cond (Nat.beq j' q.1) 1 0 = _; rw [e]⟩

theorem fib_congr (D : Nat → Bool) (β : Nat → Nat) (a a' : Nat → Nat) (g : Nat) :
    ∀ n, (∀ j, j < n → D j = true → a j = a' j) → fibN D β a n g = fibN D β a' n g
  | 0, _ => rfl
  | n + 1, h => by
    show fibN D β a n g + cond (D n && Nat.beq (β n) g) (a n) 0 = fibN D β a' n g + cond (D n && Nat.beq (β n) g) (a' n) 0
    rw [fib_congr D β a a' g n (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases hd : D n
    · rfl
    · rw [h n (Nat.lt_succ_self n) hd]

theorem beq_shift (c t' t : Nat) : Nat.beq (c + t') (c + t) = Nat.beq t' t := by
  match Nat.decEq t' t with
  | isTrue e => rw [e, beq_self, beq_self]
  | isFalse ne =>
    rw [LibAccMod2Affine.beq_ne ne, LibAccMod2Affine.beq_ne (fun h => ne (LibAccKillJunta.add_cancel t' t c
      (by rw [Nat.add_comm t' c, Nat.add_comm t c]; exact h)))]

theorem sw_ind (b : Nat → Bool) (t : Nat) : ∀ L, t < L → sw (fun t' => cond (Nat.beq t' t) 1 0) b L = cond (b t) 1 0
  | 0, h => absurd h (Nat.not_lt_zero t)
  | L + 1, h => by
    show sw (fun t' => cond (Nat.beq t' t) 1 0) b L + cond (b L) (cond (Nat.beq L t) 1 0) 0 = cond (b t) 1 0
    match Nat.lt_or_ge t L with
    | .inl l =>
      rw [sw_ind b t L l, LibAccMod2Affine.beq_ne (Nat.ne_of_gt l)]
      cases b L <;> exact Nat.add_zero _
    | .inr l =>
      have e : t = L := Nat.le_antisymm (Nat.le_of_lt_succ h) l
      rw [sw_coef _ (fun _ => 0) b L (fun t' ht' => by
          rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt (show t' < t by rw [e]; exact ht'))]; rfl),
        LibAccBlocks.sw_zero, Nat.zero_add, e, beq_self]
      cases b L <;> rfl

theorem ind6 (b1 b2 : Bool) (h : md 6 (cond b1 1 0) = md 6 (cond b2 1 0)) : b1 = b2 := by
  cases b1 <;> cases b2
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

theorem congr_sel (D pk c : Nat → Bool) (β : Nat → Nat) (a a' : Nat → Nat) (n g : Nat) (h : ∀ j, a j = a' j) :
    fibN D β (aP (fun j => cond (D j) (pk j) (c j)) a) n g = fibN D β (aP pk a') n g ∧
    fibN D β (aN (fun j => cond (D j) (pk j) (c j)) a) n g = fibN D β (aN pk a') n g :=
  ⟨fib_congr _ _ _ _ g n (fun j _ hj => by
      show cond (cond (D j) (pk j) (c j)) (a j) 0 = cond (pk j) (a' j) 0
      rw [hj, h j]; rfl),
   fib_congr _ _ _ _ g n (fun j _ hj => by
      show cond (cond (D j) (pk j) (c j)) 0 (a j) = cond (pk j) 0 (a' j)
      rw [hj, h j]; rfl)⟩

/-- **Signed blocks with fixed literals: no output determined by s forms mod 6 on the inputs agreeing with K
  computes MOD_5 on n ≥ 4 L bits when 6^L · 6^(|K| + s) < 7^L.** -/
theorem lin_fix (K : List (Prod Nat Bool)) (s : Nat) (A : Nat → Nat → Nat) (L n : Nat)
    (hL : 6 ^ L * 6 ^ (K.length + s) < 7 ^ L) (hn : L * 4 ≤ n)
    (Out : (Nat → Bool) → Bool) (hcomp : ∀ x, Out x = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0)
    (hinv : ∀ x y, (∀ j, memK K j = true → x j = cK K j) → (∀ j, memK K j = true → y j = cK K j) →
      (∀ i, i < s → md 6 (sw (A i) x n) = md 6 (sw (A i) y n)) → Out x = Out y) : False := by
  have Lpos : 0 < L := by
    cases L with
    | zero =>
      have h1 : 6 ^ (K.length + s) < 1 := by
        have t : 6 ^ 0 * 6 ^ (K.length + s) < 7 ^ 0 := hL
        rw [Nat.pow_zero, Nat.one_mul] at t; exact t
      exact absurd (Nat.lt_of_lt_of_le h1 (LibAccSignLin.pow6_pos _)) (Nat.lt_irrefl _)
    | succ k => exact Nat.succ_pos k
  match seg_okA (K.length + s) (ext K A) L 0 hL, seg_okA (K.length + s) (ext K A) L 1 hL,
    seg_okA (K.length + s) (ext K A) L 2 hL, seg_okA (K.length + s) (ext K A) L 3 hL, Nat.le.dest hn with
  | ⟨a1, a2, ha⟩, ⟨b1, b2, hb⟩, ⟨c1, c2, hcc⟩, ⟨d1, d2, hd⟩, ⟨e, he⟩ =>
    have ok := pick_okA (K.length + s) (ext K A) L a1 a2 b1 b2 c1 c2 d1 d2 ha hb hcc hd
    have hbB : ∀ j, j < n → Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j = true → dv L j < 4 := by
      intro j _ hj
      apply dv_lt L Lpos j 4
      cases q : Nat.ble (L * 4) j
      · match Nat.lt_or_ge j (L * 4) with
        | .inl l => exact l
        | .inr l => rw [Nat.ble_eq_true_of_le l] at q; exact absurd q (by decide)
      · have z : Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j = false := by
          show cond (Nat.ble (L * 4) j) false _ = false; rw [q]; rfl
        rw [z] at hj; exact absurd hj (by decide)
    -- fixed positions are outside the signed blocks
    have killE : ∀ j, memK K j = true → Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j = false := by
      intro j hm
      match Nat.lt_or_ge j (L * 4) with
      | .inr l =>
        show cond (Nat.ble (L * 4) j) false _ = false
        rw [Nat.ble_eq_true_of_le l]; rfl
      | .inl l =>
        have gl : dv L j < 4 := dv_lt L Lpos j 4 l
        have tl : md L j < L := md_lt Lpos j
        have hj : j = L * dv L j + md L j := spec L j
        match ext_lo A j K hm with
        | ⟨k, hk, hext⟩ =>
          have o := ok (dv L j) gl
          have s6 := o.2.2.1 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))
          rw [sumM_sw (K.length + s) (ext K A) k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) L (L * dv L j) _ o.1,
            sumM_sw (K.length + s) (ext K A) k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) L (L * dv L j) _ o.2.1] at s6
          have key : ∀ t', Nat.beq (L * dv L j + t') j = Nat.beq t' (md L j) := by
            intro t'
            have q := beq_shift (L * dv L j) t' (md L j)
            rw [← hj] at q
            exact q
          have co : ∀ t', t' < L → ext K A k (L * dv L j + t') = cond (Nat.beq t' (md L j)) 1 0 := by
            intro t' _
            rw [hext, key]
          rw [sw_coef _ _ _ L co, sw_coef _ _ _ L co, sw_ind _ _ L tl, sw_ind _ _ L tl] at s6
          have bb := ind6 _ _ s6
          have es := E_seg (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L (dv L j) (md L j) gl tl
          rw [← hj] at es
          rw [es, bb]
          cases nthB (pick a2 b2 c2 d2 (dv L j)) (md L j) <;> rfl
    have hk : ∀ i, i < K.length + s → ∀ g, g < 4 →
        md 6 (fibN (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (fun j => dv L j)
          (aP (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (ext K A i)) n g)
        = md 6 (fibN (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (fun j => dv L j)
          (aN (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (ext K A i)) n g) := by
      intro i hi g hg
      rw [← he, seg_fib L 4 e _ (E_out _ _ L) _ g hg, seg_fib L 4 e _ (E_out _ _ L) _ g hg, win_P _ _ L g hg,
        win_N _ _ L g hg]
      have o := ok g hg
      have s6 := o.2.2.1 i hi
      rw [sumM_sw _ (ext K A) i hi L (L * g) _ o.1, sumM_sw _ (ext K A) i hi L (L * g) _ o.2.1] at s6
      exact bal6 _ _ _ L s6
    -- the base point: signed-block signs inside, fixed values outside
    apply sign_gen (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (fun j => dv L j)
      (fun j => cond (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j) (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j)
        (cK K j)) n 4 (Nat.le_refl 4) hbB Out hcomp
    · intro u
      apply hinv
      · intro j hm
        show xor (cond (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j) _ (cK K j))
          (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j && u (dv L j)) = cK K j
        rw [killE j hm]
        cases cK K j <;> rfl
      · intro j hm
        show cond (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j) _ (cK K j) = cK K j
        rw [killE j hm]; rfl
      · intro i hi
        apply sign_kill _ _ (A i) _ n 4 hbB
        intro g hg
        have t := hk (K.length + i) (Nat.add_lt_add_left hi _) g hg
        have cs := congr_sel (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L)
          (cK K) (fun j => dv L j) (A i) (ext K A (K.length + i)) n g (fun j => (ext_hi A i j K).symm)
        rw [cs.1, cs.2]
        exact t
    · intro g hg
      have cs := congr_sel (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L)
        (cK K) (fun j => dv L j) (fun _ => 1) (fun _ => 1) n g (fun _ => rfl)
      rw [cs.1, cs.2,
        ← he, seg_fib L 4 e _ (E_out _ _ L) _ g hg, seg_fib L 4 e _ (E_out _ _ L) _ g hg, win_P _ _ L g hg,
        win_N _ _ L g hg]
      have o := ok g hg
      have c5 := o.2.2.2
      rw [cntM_sw L _ o.1, cntM_sw L _ o.2.1] at c5
      exact sz5 _ _ L c5

end LibAccSignFix

#print axioms LibAccSignFix.ext_hi
#print axioms LibAccSignFix.ext_lo
#print axioms LibAccSignFix.fib_congr
#print axioms LibAccSignFix.beq_shift
#print axioms LibAccSignFix.sw_ind
#print axioms LibAccSignFix.ind6
#print axioms LibAccSignFix.congr_sel
#print axioms LibAccSignFix.lin_fix
