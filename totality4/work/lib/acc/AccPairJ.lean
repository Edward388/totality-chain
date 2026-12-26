/-
  lib/acc/AccPairJ.lean — T46 shared library, P vs NP cell 5' (round 929c, W65 route (f), part 3). **The F_4 product
  functional of the half-parity AND at a zero pair.** b2_add: b2(a + b) = b2 a xor b2 b xor (a odd and b odd), so
  pandF n h y is the AND of the parities of the two halves (pand_eq). X J h q1 q2 m = Lf J m of the shifted AND; one
  more input moves the pair (X false, X true) of one half by (f, t) -> (u f + t, u t + f) (X_lo, X_hi). If J is 0 at
  exactly one input x of the first half and one input y of the second half (u = 1 there) and pw (J i) is not 1
  elsewhere, then Lf J n (pandF n h) is not 0 (pand_nz). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccM6Lf
import lib.acc.AccPandCoef
namespace LibAccPairJ
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf Lf_congr)
open LibAccM6Lf (oddN)
open LibAccSubXor (upd cntB bne)
open LibAccSubXorTop (b2f)
open LibAccFacetCount (cntS)
open LibAccPandCoef (pandF)
theorem b2_add0 : ∀ b, b2f (0 + b) = xor (xor (b2f 0) (b2f b)) (oddN 0 && oddN b)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | b + 4 => b2_add0 b

theorem b2_add1 : ∀ b, b2f (1 + b) = xor (xor (b2f 1) (b2f b)) (oddN 1 && oddN b)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | b + 4 => b2_add1 b

theorem b2_add2 : ∀ b, b2f (2 + b) = xor (xor (b2f 2) (b2f b)) (oddN 2 && oddN b)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | b + 4 => b2_add2 b

theorem b2_add3 : ∀ b, b2f (3 + b) = xor (xor (b2f 3) (b2f b)) (oddN 3 && oddN b)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | b + 4 => b2_add3 b

theorem b2_add : ∀ a b, b2f (a + b) = xor (xor (b2f a) (b2f b)) (oddN a && oddN b)
  | 0, b => b2_add0 b
  | 1, b => b2_add1 b
  | 2, b => b2_add2 b
  | 3, b => b2_add3 b
  | a + 4, b => by
    rw [Nat.add_right_comm a 4 b]
    exact b2_add a b

theorem od_succ : ∀ c, oddN (c + 1) = !oddN c
  | 0 => rfl
  | 1 => rfl
  | c + 2 => od_succ c

theorem od_add_cond (c : Nat) (B : Bool) : oddN (c + cond B 1 0) = xor (oddN c) B := by
  cases B
  · show oddN c = xor (oddN c) false
    cases oddN c <;> rfl
  · show oddN (c + 1) = xor (oddN c) true
    rw [od_succ]; cases oddN c <;> rfl

theorem cnt_compl (P Q y : Nat → Bool) (hPQ : ∀ j, Q j = !P j) : ∀ n, cntB y n = cntS P y n + cntS Q y n
  | 0 => rfl
  | k + 1 => by
    show cntB y k + cond (y k) 1 0 = (cntS P y k + cond (P k && y k) 1 0) + (cntS Q y k + cond (Q k && y k) 1 0)
    rw [cnt_compl P Q y hPQ k, hPQ k]
    generalize cntS P y k = A
    generalize cntS Q y k = B
    cases P k <;> cases y k
    · exact (show A + B + 0 = A + 0 + (B + 0) by lib_nat)
    · exact (show A + B + 1 = A + 0 + (B + 1) by lib_nat)
    · exact (show A + B + 0 = A + 0 + (B + 0) by lib_nat)
    · exact (show A + B + 1 = A + 1 + (B + 0) by lib_nat)

def P1 (h : Nat) : Nat → Bool := fun j => Nat.blt j h
def P2 (h : Nat) : Nat → Bool := fun j => !Nat.blt j h

theorem pand_eq (n h : Nat) (y : Nat → Bool) :
    pandF n h y = (oddN (cntS (P1 h) y n) && oddN (cntS (P2 h) y n)) := by
  show xor (xor (b2f (cntB y n)) (b2f (cntS (P1 h) y n))) (b2f (cntS (P2 h) y n)) = _
  rw [cnt_compl (P1 h) (P2 h) y (fun _ => rfl) n, b2_add]
  generalize b2f (cntS (P1 h) y n) = c
  generalize b2f (cntS (P2 h) y n) = d
  generalize oddN (cntS (P1 h) y n) = e
  generalize oddN (cntS (P2 h) y n) = f
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem upd_same (y : Nat → Bool) (m : Nat) (b : Bool) : upd y m b m = b := by
  show cond (Nat.beq m m) b (y m) = b
  rw [LibMod.beq_self]; rfl

theorem cntS_upd (P y : Nat → Bool) (k : Nat) (b : Bool) : ∀ m, m ≤ k → cntS P (upd y k b) m = cntS P y m
  | 0, _ => rfl
  | m + 1, hm => by
    show cntS P (upd y k b) m + cond (P m && upd y k b m) 1 0 = cntS P y m + cond (P m && y m) 1 0
    have e : upd y k b m = y m := by
      show cond (Nat.beq m k) b (y m) = y m
      rw [bne m k (Nat.ne_of_lt hm)]; rfl
    rw [cntS_upd P y k b m (Nat.le_of_succ_le hm), e]

theorem cntS_succ_upd (P y : Nat → Bool) (m : Nat) (b : Bool) :
    cntS P (upd y m b) (m + 1) = cntS P y m + cond (P m && b) 1 0 := by
  show cntS P (upd y m b) m + cond (P m && upd y m b m) 1 0 = _
  rw [cntS_upd P y m b m (Nat.le_refl m), upd_same]

def F (h : Nat) (q1 q2 : Bool) (m : Nat) (y : Nat → Bool) : Bool :=
  xor q1 (oddN (cntS (P1 h) y m)) && xor q2 (oddN (cntS (P2 h) y m))

theorem F_upd (h : Nat) (q1 q2 : Bool) (m : Nat) (y : Nat → Bool) (b : Bool) :
    F h q1 q2 (m + 1) (upd y m b) = F h (xor q1 (P1 h m && b)) (xor q2 (P2 h m && b)) m y := by
  unfold F
  rw [cntS_succ_upd, cntS_succ_upd, od_add_cond, od_add_cond]
  generalize oddN (cntS (P1 h) y m) = e
  generalize oddN (cntS (P2 h) y m) = f
  generalize (P1 h m && b) = c
  generalize (P2 h m && b) = d
  cases q1 <;> cases q2 <;> cases e <;> cases f <;> cases c <;> cases d <;> rfl

def X (J : Nat → Nat) (h : Nat) (q1 q2 : Bool) (m : Nat) : F4 := Lf J m (F h q1 q2 m)

theorem X_succ (J : Nat → Nat) (h : Nat) (q1 q2 : Bool) (m : Nat) :
    X J h q1 q2 (m + 1) = add (mul (pw (J m)) (X J h q1 q2 m)) (X J h (xor q1 (P1 h m)) (xor q2 (P2 h m)) m) := by
  show add (mul (pw (J m)) (Lf J m (fun y => F h q1 q2 (m + 1) (upd y m false))))
    (Lf J m (fun y => F h q1 q2 (m + 1) (upd y m true))) = _
  rw [Lf_congr J m (fun y => F h q1 q2 (m + 1) (upd y m false)) (F h q1 q2 m) (fun y => by
      rw [F_upd]; cases P1 h m <;> cases P2 h m <;> cases q1 <;> cases q2 <;> rfl),
    Lf_congr J m (fun y => F h q1 q2 (m + 1) (upd y m true)) (F h (xor q1 (P1 h m)) (xor q2 (P2 h m)) m) (fun y => by
      rw [F_upd]; cases P1 h m <;> cases P2 h m <;> rfl)]
  rfl

theorem p1_lo (h m : Nat) (hm : m < h) : P1 h m = true := Nat.ble_eq_true_of_le hm

theorem p1_hi (h m : Nat) (hm : h ≤ m) : P1 h m = false := by
  show Nat.blt m h = false
  cases e : Nat.blt m h
  · rfl
  · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) hm) (Nat.lt_irrefl m)

theorem X_lo (J : Nat → Nat) (h : Nat) (q1 q2 : Bool) (m : Nat) (hm : m < h) :
    X J h q1 q2 (m + 1) = add (mul (pw (J m)) (X J h q1 q2 m)) (X J h (!q1) q2 m) := by
  rw [X_succ]
  have e1 : P1 h m = true := p1_lo h m hm
  have e2 : P2 h m = false := show (!Nat.blt m h) = false by rw [show Nat.blt m h = true from e1]; rfl
  rw [e1, e2]; cases q1 <;> cases q2 <;> rfl

theorem X_hi (J : Nat → Nat) (h : Nat) (q1 q2 : Bool) (m : Nat) (hm : h ≤ m) :
    X J h q1 q2 (m + 1) = add (mul (pw (J m)) (X J h q1 q2 m)) (X J h q1 (!q2) m) := by
  rw [X_succ]
  have e1 : P1 h m = false := p1_hi h m hm
  have e2 : P2 h m = true := show (!Nat.blt m h) = true by rw [show Nat.blt m h = false from e1]; rfl
  rw [e1, e2]; cases q1 <;> cases q2 <;> rfl

theorem sA (u f t : F4) (hu : u ≠ .o) (hs : add f t ≠ .z) : add (add (mul u f) t) (add (mul u t) f) ≠ .z := by
  revert hu hs; cases u <;> cases f <;> cases t <;> decide

theorem sB (f t : F4) (hs : add f t ≠ .z) : add (add (mul .o f) t) (add (mul .o t) f) = .z ∧ add (mul .o f) t ≠ .z := by
  revert hs; cases f <;> cases t <;> decide

theorem sC (u f t : F4) (hu : u ≠ .o) (hs : add f t = .z) (hf : f ≠ .z) :
    add (add (mul u f) t) (add (mul u t) f) = .z ∧ add (mul u f) t ≠ .z := by
  revert hu hs hf; cases u <;> cases f <;> cases t <;> decide

theorem not_lt_of_le' {a b : Nat} (h : b ≤ a) : ¬ a < b := fun hl => Nat.lt_irrefl a (Nat.lt_of_lt_of_le hl h)

theorem ph1 (J : Nat → Nat) (h x : Nat) (hJx : J x = 0) (hu : ∀ i, i < h → i ≠ x → pw (J i) ≠ .o) :
    ∀ m, m ≤ h → (∀ q1, X J h q1 false m = .z) ∧
      (m ≤ x → add (X J h false true m) (X J h true true m) ≠ .z) ∧
      (x < m → add (X J h false true m) (X J h true true m) = .z ∧ X J h false true m ≠ .z)
  | 0, _ => ⟨fun q1 => by cases q1 <;> rfl, fun _ => by show add (bf false) (bf true) ≠ .z; decide, fun hx => absurd hx (Nat.not_lt_zero x)⟩
  | m + 1, hm => by
    have hm' : m < h := hm
    have ih := ph1 J h x hJx hu m (Nat.le_of_succ_le hm)
    refine ⟨fun q1 => ?_, ?_⟩
    · rw [X_lo J h q1 false m hm', ih.1 q1, ih.1 (!q1), mul_z, add_z]
    · rw [X_lo J h false true m hm', X_lo J h true true m hm']
      show (m + 1 ≤ x → add (add (mul (pw (J m)) (X J h false true m)) (X J h true true m))
          (add (mul (pw (J m)) (X J h true true m)) (X J h false true m)) ≠ .z) ∧
        (x < m + 1 → add (add (mul (pw (J m)) (X J h false true m)) (X J h true true m))
          (add (mul (pw (J m)) (X J h true true m)) (X J h false true m)) = .z ∧
          add (mul (pw (J m)) (X J h false true m)) (X J h true true m) ≠ .z)
      match Nat.lt_or_ge m x with
      | .inl hlt =>
        have hux : pw (J m) ≠ .o := hu m hm' (Nat.ne_of_lt hlt)
        exact ⟨fun _ => sA _ _ _ hux (ih.2.1 (Nat.le_of_lt hlt)),
          fun hx => absurd hlt (not_lt_of_le' (Nat.le_of_lt_succ hx))⟩
      | .inr hge =>
        match Nat.eq_or_lt_of_le hge with
        | .inl he =>
          have hs := ih.2.1 (Nat.le_of_eq he.symm)
          have ho : pw (J m) = .o := by rw [← he, hJx]; rfl
          rw [ho]
          exact ⟨fun h1 => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) h1) (not_lt_of_le' hge), fun _ => sB _ _ hs⟩
        | .inr hlt =>
          have hux : pw (J m) ≠ .o := hu m hm' (fun e => absurd hlt (by rw [e]; exact Nat.lt_irrefl x))
          have hc := ih.2.2 hlt
          exact ⟨fun h1 => absurd (Nat.lt_of_lt_of_le hlt (Nat.le_of_succ_le h1)) (Nat.lt_irrefl x),
            fun _ => sC _ _ _ hux hc.1 hc.2⟩

theorem ph2 (J : Nat → Nat) (h x yy n : Nat) (hx : x < h) (hJx : J x = 0) (hJy : J yy = 0) (hy : h ≤ yy)
    (hu : ∀ i, i < n → i ≠ x → i ≠ yy → pw (J i) ≠ .o) (hhn : h ≤ n) :
    ∀ k, h + k ≤ n →
      (h + k ≤ yy → add (X J h false false (h + k)) (X J h false true (h + k)) ≠ .z) ∧
      (yy < h + k → add (X J h false false (h + k)) (X J h false true (h + k)) = .z ∧ X J h false false (h + k) ≠ .z)
  | 0, _ => by
    have p := ph1 J h x hJx (fun i hi hix => hu i (Nat.lt_of_lt_of_le hi hhn) hix
      (fun e => absurd (Nat.lt_of_lt_of_le hi hy) (by rw [e]; exact Nat.lt_irrefl yy))) h (Nat.le_refl h)
    have q := p.2.2 hx
    refine ⟨fun _ => ?_, fun hl => absurd hl (not_lt_of_le' hy)⟩
    show add (X J h false false h) (X J h false true h) ≠ .z
    rw [p.1 false]
    intro e
    exact q.2 (by rw [← e]; cases X J h false true h <;> rfl)
  | k + 1, hk => by
    have hk' : h + k < n := hk
    have ih := ph2 J h x yy n hx hJx hJy hy hu hhn k (Nat.le_of_succ_le hk)
    have hhk : h ≤ h + k := Nat.le_add_right h k
    show (h + k + 1 ≤ yy → add (X J h false false (h + k + 1)) (X J h false true (h + k + 1)) ≠ .z) ∧
      (yy < h + k + 1 → add (X J h false false (h + k + 1)) (X J h false true (h + k + 1)) = .z ∧ X J h false false (h + k + 1) ≠ .z)
    rw [X_hi J h false false (h + k) hhk, X_hi J h false true (h + k) hhk]
    have hxm : h + k ≠ x := fun e => absurd (Nat.lt_of_lt_of_le hx hhk) (by rw [e]; exact Nat.lt_irrefl x)
    match Nat.lt_or_ge (h + k) yy with
    | .inl hlt =>
      have hux : pw (J (h + k)) ≠ .o := hu (h + k) hk' hxm (Nat.ne_of_lt hlt)
      exact ⟨fun _ => sA _ _ _ hux (ih.1 (Nat.le_of_lt hlt)),
        fun h2 => absurd hlt (not_lt_of_le' (Nat.le_of_lt_succ h2))⟩
    | .inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | .inl he =>
        have hs := ih.1 (Nat.le_of_eq he.symm)
        have ho : pw (J (h + k)) = .o := by rw [← he, hJy]; rfl
        rw [ho]
        exact ⟨fun h1 => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self (h + k)) h1) (not_lt_of_le' hge),
          fun _ => sB _ _ hs⟩
      | .inr hlt =>
        have hux : pw (J (h + k)) ≠ .o := hu (h + k) hk' hxm (fun e => absurd hlt (by rw [e]; exact Nat.lt_irrefl yy))
        have hc := ih.2 hlt
        exact ⟨fun h1 => absurd (Nat.lt_of_lt_of_le hlt (Nat.le_of_succ_le h1)) (Nat.lt_irrefl yy),
          fun _ => sC _ _ _ hux hc.1 hc.2⟩

theorem pand_nz (J : Nat → Nat) (n h x yy : Nat) (hx : x < h) (hy : h ≤ yy) (hyn : yy < n)
    (hJx : J x = 0) (hJy : J yy = 0) (hu : ∀ i, i < n → i ≠ x → i ≠ yy → pw (J i) ≠ .o) :
    Lf J n (pandF n h) ≠ .z := by
  have hhn : h ≤ n := Nat.le_of_lt (Nat.lt_of_le_of_lt hy hyn)
  obtain ⟨k, hk⟩ := Nat.le.dest hhn
  have r := (ph2 J h x yy n hx hJx hJy hy hu hhn k (Nat.le_of_eq hk)).2 (by rw [hk]; exact hyn)
  have e : Lf J n (pandF n h) = X J h false false n :=
    Lf_congr J n _ _ (fun y => by
      rw [pand_eq]; unfold F
      cases oddN (cntS (P1 h) y n) <;> cases oddN (cntS (P2 h) y n) <;> rfl)
  rw [e, ← hk]; exact r.2

end LibAccPairJ

#print axioms LibAccPairJ.b2_add0
#print axioms LibAccPairJ.b2_add1
#print axioms LibAccPairJ.b2_add2
#print axioms LibAccPairJ.b2_add3
#print axioms LibAccPairJ.b2_add
#print axioms LibAccPairJ.od_succ
#print axioms LibAccPairJ.od_add_cond
#print axioms LibAccPairJ.cnt_compl
#print axioms LibAccPairJ.P1
#print axioms LibAccPairJ.P2
#print axioms LibAccPairJ.pand_eq
#print axioms LibAccPairJ.upd_same
#print axioms LibAccPairJ.cntS_upd
#print axioms LibAccPairJ.cntS_succ_upd
#print axioms LibAccPairJ.F
#print axioms LibAccPairJ.F_upd
#print axioms LibAccPairJ.X
#print axioms LibAccPairJ.X_succ
#print axioms LibAccPairJ.p1_lo
#print axioms LibAccPairJ.p1_hi
#print axioms LibAccPairJ.X_lo
#print axioms LibAccPairJ.X_hi
#print axioms LibAccPairJ.sA
#print axioms LibAccPairJ.sB
#print axioms LibAccPairJ.sC
#print axioms LibAccPairJ.not_lt_of_le'
#print axioms LibAccPairJ.ph1
#print axioms LibAccPairJ.ph2
#print axioms LibAccPairJ.pand_nz
