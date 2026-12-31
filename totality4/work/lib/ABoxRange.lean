/-
  lib/ABoxRange.lean — T46 shared library (certificate checker for odd perfect numbers with primes in ranges):
    sg_horner, sg_mono   sg(p, m+1) = 1 + p sg(p, m);  p ≤ c ⇒ sg(c, m) p^m ≤ sg(p, m) c^m  (σ(p^m)/p^m decreases in p)
    RB                   an entry box: P ∈ [PB, PC], exponent ∈ [lo, hi]  (PC, hi optional)
    low_entry, up_entry  local lower / upper factors from a box
    RCert, checkR        leaves low, up, forced i q, empty i, noprime i (checks only PB..PC, compF), chainBad i;
                         nodes splitE i v (exponent), splitP i m (prime range), tight i (P_(i+1) ≥ PB_i + 1)
    checkR_sound         checkR B c = true, increasing primes inside the boxes, Euler's condition, perfect  ⇒  False
    not_perfect_range    from distinct increasing odd primes inside the boxes
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ABoxCheck
import lib.ClassOneData

namespace LibABoxRange
open DetChain LibInt LibMod LibAOddPerfectList LibAOddEuler LibASigLower LibASigUpper LibAPerfDvd
open LibAPowCycle LibANoSetCheck LibANoSets LibABoxCheck

/-! ### Monotonicity of σ(p^m)/p^m in p -/

theorem sg_horner (p : Nat) : ∀ m, sg p (m + 1) = 1 + p * sg p m
  | 0 => by show 1 + 1 * p = 1 + p * 1; lib_nat
  | m + 1 => by
    show sg p (m + 1) + p ^ (m + 1) * p = 1 + p * (sg p m + p ^ (m + 1))
    rw [sg_horner p m]
    generalize sg p m = u; generalize p ^ (m + 1) = v; lib_nat

theorem sg_mono {p c : Nat} (hpc : p ≤ c) : ∀ m, sg c m * p ^ m ≤ sg p m * c ^ m
  | 0 => Nat.le_refl _
  | m + 1 => by
    rw [sg_horner c m, sg_horner p m]
    have ih := sg_mono hpc m
    have hpow : p ^ m * p ≤ c ^ m * c := Nat.pow_le_pow_left hpc (m + 1)
    have e1 : (1 + c * sg c m) * p ^ (m + 1) = p ^ m * p + c * p * (sg c m * p ^ m) := by
      show (1 + c * sg c m) * (p ^ m * p) = _
      generalize sg c m = u; generalize p ^ m = v; lib_nat
    have e2 : (1 + p * sg p m) * c ^ (m + 1) = c ^ m * c + c * p * (sg p m * c ^ m) := by
      show (1 + p * sg p m) * (c ^ m * c) = _
      generalize sg p m = u; generalize c ^ m = v; lib_nat
    rw [e1, e2]
    exact Nat.add_le_add hpow (Nat.mul_le_mul_left _ ih)

/-! ### Boxes -/

structure RB where
  PB : Nat
  PC : Option Nat
  lo : Nat
  hi : Option Nat

def inR (x : Nat × Nat) (b : RB) : Prop := b.PB ≤ x.1 ∧ hiOK b.PC x.1 ∧ b.lo ≤ x.2 ∧ hiOK b.hi x.2

def inRL : List (Nat × Nat) → List RB → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: L, b :: B => inR x b ∧ inRL L B

def lowNum (b : RB) : Nat := match b.PC with
  | none => 1
  | some c => sg (c + 1) b.lo

def lowDen (b : RB) : Nat := match b.PC with
  | none => 1
  | some c => (c + 1) ^ b.lo

def upNum (b : RB) : Nat := cond (exactAt b.hi b.lo) (sg (b.PB + 1) b.lo) (b.PB + 1)

def upDen (b : RB) : Nat := cond (exactAt b.hi b.lo) ((b.PB + 1) ^ b.lo) b.PB

theorem low_entry {x : Nat × Nat} {b : RB} (hp : LibPrimePow.Prime (x.1 + 1)) (hx : inR x b) {Sx : Nat}
    (hS : LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) = (Sx : Int)) : (x.1 + 1) ^ x.2 * lowNum b ≤ Sx * lowDen b := by
  unfold lowNum lowDen
  have hPC := hx.2.1
  revert hPC
  cases b.PC with
  | none =>
    intro _
    have h0 := sig_ratio hp (Nat.zero_le x.2) hS
    show (x.1 + 1) ^ x.2 * 1 ≤ Sx * 1
    have e1 : sg (x.1 + 1) 0 * (x.1 + 1) ^ x.2 = (x.1 + 1) ^ x.2 * 1 := Nat.mul_comm _ _
    rw [← e1]; exact h0
  | some c =>
    intro hc
    have hc' : x.1 + 1 ≤ c + 1 := Nat.succ_le_succ hc
    have h1 := sig_ratio hp hx.2.2.1 hS
    have h2 := sg_mono hc' b.lo
    show (x.1 + 1) ^ x.2 * sg (c + 1) b.lo ≤ Sx * (c + 1) ^ b.lo
    have hY := LibMobiusPow.pw_pos (Nat.succ_pos x.1) b.lo
    apply Nat.le_of_mul_le_mul_right _ hY
    generalize (x.1 + 1) ^ x.2 = X at h1 ⊢
    generalize (x.1 + 1) ^ b.lo = Y at h1 h2 hY ⊢
    generalize (c + 1) ^ b.lo = Z at h2 ⊢
    generalize sg (c + 1) b.lo = s1 at h2 ⊢
    generalize sg (x.1 + 1) b.lo = s2 at h1 h2
    have a1 : X * s1 * Y ≤ X * (s2 * Z) := by
      have := Nat.mul_le_mul_left X h2
      have e : X * s1 * Y = X * (s1 * Y) := by lib_nat
      rw [e]; exact this
    have a2 : X * (s2 * Z) ≤ Sx * Z * Y := by
      have := Nat.mul_le_mul_right Z h1
      have e1 : X * (s2 * Z) = s2 * X * Z := by lib_nat
      have e2 : Sx * Z * Y = Sx * Y * Z := by lib_nat
      rw [e1, e2]; exact this
    exact Nat.le_trans a1 a2

theorem up_entry {x : Nat × Nat} {b : RB} (hp : LibPrimePow.Prime (x.1 + 1)) (hx : inR x b) (hB : 1 ≤ b.PB) {Sx : Nat}
    (hS : LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) = (Sx : Int)) : Sx * upDen b ≤ (x.1 + 1) ^ x.2 * upNum b := by
  unfold upDen upNum
  cases he : exactAt b.hi b.lo with
  | false => exact up_free hp hB hx.1 hS
  | true =>
    have ea : x.2 = b.lo := exact_eq he hx.2.2.1 hx.2.2.2
    have eS : Sx = sg (x.1 + 1) x.2 := sig_exact hp hS
    show Sx * (b.PB + 1) ^ b.lo ≤ (x.1 + 1) ^ x.2 * sg (b.PB + 1) b.lo
    rw [eS, ea]
    have := sg_mono (Nat.succ_le_succ hx.1) b.lo
    rw [Nat.mul_comm ((x.1 + 1) ^ b.lo)]
    exact this

/-! ### Products over a list -/

def prodL (f : RB → Nat) : List RB → Nat
  | [] => 1
  | b :: B => f b * prodL f B

def allPB : List RB → Bool
  | [] => true
  | b :: B => Nat.ble 1 b.PB && allPB B

theorem low_list (L : List (Nat × Nat)) : ∀ B : List RB, primesP L → distinctP L → inRL L B →
    ∃ S : Nat, LibDivFun.sig intR 1 (nval L) = (S : Int) ∧ nval L * prodL lowNum B ≤ S * prodL lowDen B := by
  induction L with
  | nil =>
    intro B _ _ hB
    cases B with
    | nil => exact ⟨1, LibHeckeSigmaRel.sig_one intR, Nat.le_refl _⟩
    | cons _ _ => exact hB.elim
  | cons x L ih =>
    intro B hp hd hB
    cases B with
    | nil => exact hB.elim
    | cons b B =>
      obtain ⟨SL, hSL, hle⟩ := ih B hp.2 hd.2 hB.2
      obtain ⟨Sx, hSx⟩ := sig_nat ((x.1 + 1) ^ x.2)
      refine ⟨Sx * SL, by rw [sig_cons x L hp hd, hSx, hSL]; rfl, ?_⟩
      have h1 := low_entry hp.1 hB.1 hSx
      show (x.1 + 1) ^ x.2 * nval L * (lowNum b * prodL lowNum B) ≤ Sx * SL * (lowDen b * prodL lowDen B)
      have e1 : (x.1 + 1) ^ x.2 * nval L * (lowNum b * prodL lowNum B)
          = ((x.1 + 1) ^ x.2 * lowNum b) * (nval L * prodL lowNum B) := by
        generalize (x.1 + 1) ^ x.2 = u; generalize nval L = v; generalize lowNum b = w; generalize prodL lowNum B = z
        lib_nat
      have e2 : Sx * SL * (lowDen b * prodL lowDen B) = (Sx * lowDen b) * (SL * prodL lowDen B) := by
        generalize lowDen b = w; generalize prodL lowDen B = z; lib_nat
      rw [e1, e2]; exact Nat.mul_le_mul h1 hle

theorem up_list (L : List (Nat × Nat)) : ∀ B : List RB, primesP L → distinctP L → inRL L B → allPB B = true →
    ∃ S : Nat, LibDivFun.sig intR 1 (nval L) = (S : Int) ∧ S * prodL upDen B ≤ nval L * prodL upNum B := by
  induction L with
  | nil =>
    intro B _ _ hB _
    cases B with
    | nil => exact ⟨1, LibHeckeSigmaRel.sig_one intR, Nat.le_refl _⟩
    | cons _ _ => exact hB.elim
  | cons x L ih =>
    intro B hp hd hB hpb
    cases B with
    | nil => exact hB.elim
    | cons b B =>
      obtain ⟨hb1, hpb'⟩ := and_split hpb
      obtain ⟨SL, hSL, hle⟩ := ih B hp.2 hd.2 hB.2 hpb'
      obtain ⟨Sx, hSx⟩ := sig_nat ((x.1 + 1) ^ x.2)
      refine ⟨Sx * SL, by rw [sig_cons x L hp hd, hSx, hSL]; rfl, ?_⟩
      have h1 := up_entry hp.1 hB.1 (Nat.le_of_ble_eq_true hb1) hSx
      show Sx * SL * (upDen b * prodL upDen B) ≤ (x.1 + 1) ^ x.2 * nval L * (upNum b * prodL upNum B)
      have e1 : Sx * SL * (upDen b * prodL upDen B) = (Sx * upDen b) * (SL * prodL upDen B) := by
        generalize upDen b = w; generalize prodL upDen B = z; lib_nat
      have e2 : (x.1 + 1) ^ x.2 * nval L * (upNum b * prodL upNum B)
          = ((x.1 + 1) ^ x.2 * upNum b) * (nval L * prodL upNum B) := by
        generalize (x.1 + 1) ^ x.2 = u; generalize nval L = v; generalize upNum b = w; generalize prodL upNum B = z
        lib_nat
      rw [e1, e2]; exact Nat.mul_le_mul h1 hle

/-! ### Index access and updates -/

def dflt : RB := ⟨0, none, 0, none⟩

def nthR : List RB → Nat → RB
  | [], _ => dflt
  | b :: _, 0 => b
  | _ :: B, i + 1 => nthR B i

def upd : List RB → Nat → RB → List RB
  | [], _, _ => []
  | _ :: B, 0, b' => b' :: B
  | b :: B, i + 1, b' => b :: upd B i b'

theorem inR_nth : ∀ (L : List (Nat × Nat)) (B : List RB) (i : Nat), inRL L B → i < L.length → inR (nthP L i) (nthR B i)
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, 0, h, _ => h.1
  | _ :: L, _ :: B, i + 1, h, hi => inR_nth L B i h.2 (Nat.lt_of_succ_lt_succ hi)

theorem upd_in : ∀ (L : List (Nat × Nat)) (B : List RB) (i : Nat) (b' : RB), inRL L B → inR (nthP L i) b' →
    inRL L (upd B i b')
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, 0, _, h, hb => ⟨hb, h.2⟩
  | _ :: L, _ :: B, i + 1, b', h, hb => ⟨h.1, upd_in L B i b' h.2 hb⟩

theorem len_R : ∀ (L : List (Nat × Nat)) (B : List RB), inRL L B → B.length = L.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: L, _ :: B, h => congrArg Nat.succ (len_R L B h.2)

theorem chain_nth : ∀ (L : List (Nat × Nat)) (i : Nat), LibAOddPerfectNo3.chainP L → i + 1 < L.length →
    (nthP L i).1 < (nthP L (i + 1)).1
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [_], _, _, hi => absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, hc, _ => hc.1
  | _ :: y :: L, i + 1, hc, hi => chain_nth (y :: L) i hc.2 (Nat.lt_of_succ_lt_succ hi)

/-! ### Admissibility and prime-free ranges -/

def primeOK (b : RB) : Bool := match b.PC with
  | none => true
  | some c => !(Nat.beq c b.PB) || Nat.beq ((b.PB + 1) % 4) 1

def admR (b : RB) (e : Nat) : Bool := Nat.beq (e % 2) 0 || (Nat.beq (e % 4) 1 && primeOK b)

theorem admR_true {x : Nat × Nat} {b : RB} (hx : inR x b) (h : admP x) : admR b x.2 = true := by
  cases h with
  | inr ev =>
    obtain ⟨j, hj⟩ := ev
    have e : x.2 % 2 = 0 := by rw [hj]; exact mod_lin (m := 2) (k := j) (r := 0) (by decide) (by decide)
    show (Nat.beq (x.2 % 2) 0 || _) = true
    rw [e]; rfl
  | inl sp =>
    obtain ⟨⟨R, hR⟩, ⟨t, ht⟩⟩ := sp
    have e2 : x.2 % 4 = 1 := by rw [ht]; exact mod_lin (by decide) (by decide)
    have hok : primeOK b = true := by
      unfold primeOK
      have hPC := hx.2.1
      revert hPC
      cases b.PC with
      | none => intro _; rfl
      | some c =>
        intro hc
        show (!(Nat.beq c b.PB) || Nat.beq ((b.PB + 1) % 4) 1) = true
        cases hb : Nat.beq c b.PB with
        | false => rfl
        | true =>
          have ec : c = b.PB := Nat.eq_of_beq_eq_true hb
          have hc' : x.1 ≤ c := hc
          have eP : x.1 = b.PB := Nat.le_antisymm (ec ▸ hc') hx.1
          have e1 : (b.PB + 1) % 4 = 1 := by rw [← eP, hR]; exact mod_lin (by decide) (by decide)
          show (false || Nat.beq ((b.PB + 1) % 4) 1) = true
          rw [e1]; rfl
    show (Nat.beq (x.2 % 2) 0 || (Nat.beq (x.2 % 4) 1 && primeOK b)) = true
    rw [e2, hok]
    cases Nat.beq (x.2 % 2) 0 <;> rfl

/-! ### The checker -/

inductive RCert where
  | low
  | up
  | forced (i q : Nat)
  | empty (i : Nat)
  | noprime (i : Nat)
  | chainBad (i : Nat)
  | splitE (i v : Nat) (l r : RCert)
  | splitP (i m : Nat) (l r : RCert)
  | tight (i : Nat) (c : RCert)

def outside (q : Nat) (b : RB) : Bool := Nat.blt q (b.PB + 1) || match b.PC with
  | none => false
  | some c => Nat.blt (c + 1) q

def allOut (q : Nat) : List RB → Bool
  | [] => true
  | b :: B => outside q b && allOut q B

def isExactP (b : RB) : Bool := match b.PC with
  | none => false
  | some c => Nat.beq c b.PB

def forcedR (B : List RB) (i q : Nat) : Bool :=
  Nat.blt i B.length && isExactP (nthR B i) && exactAt (nthR B i).hi (nthR B i).lo && LibPrimeTest.isPrimeB q &&
    !(Nat.beq q 2) && Nat.beq (sg ((nthR B i).PB + 1) (nthR B i).lo % q) 0 && allOut q B

def emptyR (B : List RB) (i : Nat) : Bool :=
  Nat.blt i B.length && match (nthR B i).hi with
    | none => false
    | some h => allBelow (fun e => Nat.blt e (nthR B i).lo || !admR (nthR B i) e) h

/-- Divisor search from `d` upward, stopping at the first divisor `e < q` (fuel `f`). -/
def firstDiv (q : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | d, f + 1 => (Nat.blt d q && Nat.beq (q % d) 0) || firstDiv q (d + 1) f

/-- `q` has a divisor in `[2, q)`, found by searching upward from 2. -/
def compF (q : Nat) : Bool := firstDiv q 2 q

theorem firstDiv_spec (q : Nat) : ∀ f d, firstDiv q d f = true → ∃ e, d ≤ e ∧ e < q ∧ q % e = 0
  | 0, _, h => Bool.noConfusion h
  | f + 1, d, h => by
    cases hb : (Nat.blt d q && Nat.beq (q % d) 0) with
    | true =>
      obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split hb
      exact ⟨d, Nat.le_refl d, Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
    | false =>
      have h' : firstDiv q (d + 1) f = true := by
        have e : firstDiv q d (f + 1) = (false || firstDiv q (d + 1) f) := by
          show ((Nat.blt d q && Nat.beq (q % d) 0) || firstDiv q (d + 1) f) = _
          rw [hb]
        rw [e] at h; exact h
      obtain ⟨e, he, hq, hm⟩ := firstDiv_spec q f (d + 1) h'
      exact ⟨e, Nat.le_trans (Nat.le_succ d) he, hq, hm⟩

theorem not_prime_compF {q : Nat} (h : compF q = true) (hP : LibPrimePow.Prime q) : False := by
  obtain ⟨d, hd2, hd, hm⟩ := firstDiv_spec q q 2 h
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide) hd2
  rw [LibNatMod.mod_eq_md hd0] at hm
  cases hP.2 d (dvd_of_md_zero hm) with
  | inl e => rw [e] at hd2; exact absurd hd2 (by decide)
  | inr e => rw [e] at hd; exact Nat.lt_irrefl q hd

theorem addSubCancel : ∀ b n : Nat, n + b - b = n
  | 0, _ => rfl
  | b + 1, n => by
    show Nat.succ (n + b) - Nat.succ b = n
    rw [Nat.succ_sub_succ]; exact addSubCancel b n

theorem leSubOfAdd {j b c : Nat} (h : j + b ≤ c) : j ≤ c - b := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  have e : c = (j + k) + b := by
    rw [← hk, Nat.add_assoc, Nat.add_comm b k, ← Nat.add_assoc]
  rw [e, addSubCancel]
  exact Nat.le_add_right j k

/-- No prime in the range: every `k ∈ [PB, PC]` has `k + 1` composite (only `PC − PB + 1` checks). -/
def noprimeR (B : List RB) (i : Nat) : Bool :=
  Nat.blt i B.length && match (nthR B i).PC with
    | none => false
    | some c => allBelow (fun j => compF ((nthR B i).PB + j + 1)) (c - (nthR B i).PB)

def chainBadR (B : List RB) (i : Nat) : Bool :=
  Nat.blt (i + 1) B.length && match (nthR B (i + 1)).PC with
    | none => false
    | some c => Nat.ble c (nthR B i).PB

def maxN (a b : Nat) : Nat := cond (Nat.ble a b) b a

def checkR : List RB → RCert → Bool
  | B, RCert.low => Nat.blt (2 * prodL lowDen B) (prodL lowNum B)
  | B, RCert.up => allPB B && Nat.blt (prodL upNum B) (2 * prodL upDen B)
  | B, RCert.forced i q => forcedR B i q
  | B, RCert.empty i => emptyR B i
  | B, RCert.noprime i => noprimeR B i
  | B, RCert.chainBad i => chainBadR B i
  | B, RCert.splitE i v l r => Nat.blt i B.length &&
      checkR (upd B i { nthR B i with hi := some v }) l && checkR (upd B i { nthR B i with lo := v + 1 }) r
  | B, RCert.splitP i m l r => Nat.blt i B.length &&
      checkR (upd B i { nthR B i with PC := some m }) l && checkR (upd B i { nthR B i with PB := m + 1 }) r
  | B, RCert.tight i c => Nat.blt (i + 1) B.length &&
      checkR (upd B (i + 1) { nthR B (i + 1) with PB := maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) }) c

/-! ### Soundness of the leaves -/

theorem allOut_false : ∀ (L : List (Nat × Nat)) (B : List RB) (q : Nat), inRL L B → memQ L q → allOut q B = false
  | [], _, _, _, h => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | x :: L, b :: B, q, h, hm => by
    show (outside q b && allOut q B) = false
    cases hm with
    | inr hm => rw [allOut_false L B q h.2 hm]; cases outside q b <;> rfl
    | inl e =>
      have ho : outside q b = false := by
        unfold outside
        have h1 : Nat.blt q (b.PB + 1) = false := by
          cases hb : Nat.blt q (b.PB + 1) with
          | false => rfl
          | true =>
            have := Nat.le_of_ble_eq_true hb
            rw [e] at this
            exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_trans this (Nat.le_succ _))))
              (fun hh => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.succ_le_succ h.1.1)
                (Nat.le_of_succ_le_succ this))) (Nat.lt_irrefl _))
        rw [h1]
        have hPC := h.1.2.1
        revert hPC
        cases b.PC with
        | none => intro _; rfl
        | some c =>
          intro hc
          show Nat.blt (c + 1) q = false
          cases hb : Nat.blt (c + 1) q with
          | false => rfl
          | true =>
            have h2 := Nat.le_of_ble_eq_true hb
            rw [e] at h2
            have hc' : x.1 ≤ c := hc
            exact absurd (Nat.le_trans (Nat.le_of_succ_le_succ h2) hc') (Nat.not_succ_le_self _)
      rw [ho]; rfl

theorem le_of_blt_false {a b : Nat} (h : Nat.blt a b = false) (hab : a < b) : False := by
  have : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
  rw [h] at this; exact Bool.noConfusion this

theorem checkR_sound (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L)
    (hc : LibAOddPerfectNo3.chainP L) (ha : allL admP L) (h : Perf L) :
    ∀ (c : RCert) (B : List RB), checkR B c = true → inRL L B → False := by
  intro c
  induction c with
  | low =>
    intro B hcB hB
    obtain ⟨S, hS, hle⟩ := low_list L B hp hd hB
    have h' : LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int) := h
    rw [hS] at h'
    have hS2 : S = 2 * nval L := Int.ofNat.inj h'
    rw [hS2] at hle
    have e : 2 * nval L * prodL lowDen B = nval L * (2 * prodL lowDen B) := by
      generalize nval L = u; generalize prodL lowDen B = v; lib_nat
    rw [e] at hle
    have h2 := Nat.le_of_mul_le_mul_left hle (nval_pos L)
    exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hcB) h2) (Nat.lt_irrefl _)
  | up =>
    intro B hcB hB
    obtain ⟨hpb, hb⟩ := and_split hcB
    obtain ⟨S, hS, hle⟩ := up_list L B hp hd hB hpb
    have h' : LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int) := h
    rw [hS] at h'
    have hS2 : S = 2 * nval L := Int.ofNat.inj h'
    rw [hS2] at hle
    have e : 2 * nval L * prodL upDen B = nval L * (2 * prodL upDen B) := by
      generalize nval L = u; generalize prodL upDen B = v; lib_nat
    rw [e] at hle
    have h2 := Nat.le_of_mul_le_mul_left hle (nval_pos L)
    exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) h2) (Nat.lt_irrefl _)
  | forced i q =>
    intro B hcB hB
    obtain ⟨h6, hout⟩ := and_split hcB
    obtain ⟨h5, hm⟩ := and_split h6
    obtain ⟨h4, h2n⟩ := and_split h5
    obtain ⟨h3, hq⟩ := and_split h4
    obtain ⟨h2, he⟩ := and_split h3
    obtain ⟨hi, hx⟩ := and_split h2
    have hi' : i < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin := inR_nth L B i hB hi'
    have ea := exact_eq he hin.2.2.1 hin.2.2.2
    have eP : (nthP L i).1 = (nthR B i).PB := by
      have hPC := hin.2.1
      unfold isExactP at hx
      revert hx hPC
      cases (nthR B i).PC with
      | none => intro hx; exact Bool.noConfusion hx
      | some cc =>
        intro hx hcc
        have ec : cc = (nthR B i).PB := Nat.eq_of_beq_eq_true hx
        have hcc' : (nthP L i).1 ≤ cc := hcc
        exact Nat.le_antisymm (ec ▸ hcc') hin.1
    have hpi := prime_nth L i hp hi'
    have hqp := LibPrimeB.prime_of_isPrimeB hq
    have hq2 : q ≠ 2 := fun e => by rw [e] at h2n; exact Bool.noConfusion h2n
    obtain ⟨Sx, hSx⟩ := sig_nat (((nthP L i).1 + 1) ^ (nthP L i).2)
    have eS : Sx = sg ((nthP L i).1 + 1) (nthP L i).2 := sig_exact hpi hSx
    have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hqp.1
    have hmod : sg ((nthR B i).PB + 1) (nthR B i).lo % q = 0 := Nat.eq_of_beq_eq_true hm
    rw [← eP, ← ea] at hmod
    have hdv : q ∣ Sx := by rw [eS]; exact dvd_of_md_zero ((md_eq_mod hq0 _).trans hmod)
    have hmem := odd_prime_in L hp hd h (nthP L i) (entry_nth L i hi') Sx hSx hqp hq2 hdv
    rw [allOut_false L B q hB hmem] at hout
    exact Bool.noConfusion hout
  | empty i =>
    intro B hcB hB
    obtain ⟨hi, hrest⟩ := and_split hcB
    have hi' : i < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin := inR_nth L B i hB hi'
    have hadm := admR_true hin (adm_nth L i ha hi')
    have hhi := hin.2.2.2
    revert hrest hhi
    cases (nthR B i).hi with
    | none => intro hr; exact Bool.noConfusion hr
    | some hh =>
      intro hr hle
      have hf := allBelow_spec _ hh hr (nthP L i).2 hle
      have hlt : Nat.blt (nthP L i).2 (nthR B i).lo = false := by
        cases hb : Nat.blt (nthP L i).2 (nthR B i).lo with
        | false => rfl
        | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) hin.2.2.1) (Nat.lt_irrefl _)
      rw [hlt, hadm] at hf
      exact Bool.noConfusion hf
  | noprime i =>
    intro B hcB hB
    obtain ⟨hi, hrest⟩ := and_split hcB
    have hi' : i < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin := inR_nth L B i hB hi'
    have hpi := prime_nth L i hp hi'
    have hPC := hin.2.1
    revert hrest hPC
    cases (nthR B i).PC with
    | none => intro hr; exact Bool.noConfusion hr
    | some cc =>
      intro hr hle
      obtain ⟨j, hj⟩ := Nat.le.dest hin.1
      have hjc : j ≤ cc - (nthR B i).PB := leSubOfAdd (by rw [Nat.add_comm, hj]; exact hle)
      have hf := allBelow_spec _ _ hr j hjc
      rw [hj] at hf
      exact not_prime_compF hf hpi
  | chainBad i =>
    intro B hcB hB
    obtain ⟨hi, hrest⟩ := and_split hcB
    have hi' : i + 1 < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin0 := inR_nth L B i hB (Nat.lt_trans (Nat.lt_succ_self i) hi')
    have hin1 := inR_nth L B (i + 1) hB hi'
    have hch := chain_nth L i hc hi'
    have hPC := hin1.2.1
    revert hrest hPC
    cases (nthR B (i + 1)).PC with
    | none => intro hr; exact Bool.noConfusion hr
    | some cc =>
      intro hr hle
      have hcc : cc ≤ (nthR B i).PB := Nat.le_of_ble_eq_true hr
      have hle' : (nthP L (i + 1)).1 ≤ cc := hle
      exact absurd (Nat.lt_of_lt_of_le hch (Nat.le_trans hle' (Nat.le_trans hcc hin0.1))) (Nat.lt_irrefl _)
  | splitE i v l r ihl ihr =>
    intro B hcB hB
    obtain ⟨h1, hr⟩ := and_split hcB
    obtain ⟨hi, hl⟩ := and_split h1
    have hi' : i < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin := inR_nth L B i hB hi'
    cases Nat.lt_or_ge v (nthP L i).2 with
    | inl hv => exact ihr _ hr (upd_in L B i _ hB ⟨hin.1, hin.2.1, hv, hin.2.2.2⟩)
    | inr hv => exact ihl _ hl (upd_in L B i _ hB ⟨hin.1, hin.2.1, hin.2.2.1, hv⟩)
  | splitP i m l r ihl ihr =>
    intro B hcB hB
    obtain ⟨h1, hr⟩ := and_split hcB
    obtain ⟨hi, hl⟩ := and_split h1
    have hi' : i < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin := inR_nth L B i hB hi'
    cases Nat.lt_or_ge m (nthP L i).1 with
    | inl hv => exact ihr _ hr (upd_in L B i _ hB ⟨hv, hin.2.1, hin.2.2.1, hin.2.2.2⟩)
    | inr hv => exact ihl _ hl (upd_in L B i _ hB ⟨hin.1, hv, hin.2.2.1, hin.2.2.2⟩)
  | tight i c ih =>
    intro B hcB hB
    obtain ⟨hi, hr⟩ := and_split hcB
    have hi' : i + 1 < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin0 := inR_nth L B i hB (Nat.lt_trans (Nat.lt_succ_self i) hi')
    have hin1 := inR_nth L B (i + 1) hB hi'
    have hch := chain_nth L i hc hi'
    have hmax : maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) ≤ (nthP L (i + 1)).1 := by
      unfold maxN
      cases Nat.ble (nthR B (i + 1)).PB ((nthR B i).PB + 1) with
      | true => exact Nat.le_trans (Nat.succ_le_succ hin0.1) hch
      | false => exact hin1.1
    exact ih _ hr (upd_in L B (i + 1) _ hB ⟨hmax, hin1.2.1, hin1.2.2.1, hin1.2.2.2⟩)

/-- **Odd perfect numbers with increasing primes in given ranges: excluded by one certificate check.** -/
theorem not_perfect_range (L : List (Nat × Nat)) (B : List RB) (c : RCert) (hcB : checkR B c = true)
    (hB : inRL L B) (hp : primesP L) (hc : LibAOddPerfectNo3.chainP L) (ho : oddsP L) : ¬ Perf L := fun h => by
  have hd := LibAOddPerfectNo3.chain_distinct L hc
  exact checkR_sound L hp hd hc (euler_adm L (euler_form L hp hd ho h)) h c B hcB hB

/-! ### Test: the family (3, 5, 11, s), s ≥ 23, by one generated certificate (gen_range.py) -/

def cert_3_5_11 : RCert := (RCert.splitE 0 1 (RCert.empty 0) (RCert.splitE 2 1 (RCert.empty 2) (RCert.splitE 1 1 (RCert.splitE 0 2 (RCert.forced 0 13) (RCert.splitE 0 3 (RCert.empty 0) (RCert.splitE 2 2 (RCert.forced 2 7) (RCert.splitE 2 3 (RCert.empty 2) (RCert.splitE 0 4 (RCert.splitE 2 4 (RCert.splitP 3 3219 (RCert.splitP 3 3216 (RCert.forced 2 3221) (RCert.noprime 3)) (RCert.splitP 3 3220 RCert.up (RCert.splitP 3 3227 (RCert.noprime 3) (RCert.forced 2 3221)))) (RCert.splitE 2 5 (RCert.empty 2) (RCert.splitE 2 6 (RCert.splitP 3 41 (RCert.splitP 3 40 (RCert.forced 2 43) (RCert.noprime 3)) (RCert.splitP 3 42 (RCert.splitE 3 1 (RCert.empty 3) (RCert.forced 2 45319)) (RCert.splitP 3 45 (RCert.noprime 3) (RCert.forced 2 43)))) (RCert.splitE 2 7 (RCert.empty 2) (RCert.splitP 3 45 (RCert.splitP 3 42 RCert.low (RCert.noprime 3)) (RCert.splitP 3 93 (RCert.splitP 3 88 (RCert.splitP 3 67 (RCert.splitP 3 66 RCert.low (RCert.noprime 3)) (RCert.splitP 3 69 (RCert.noprime 3) (RCert.splitP 3 79 (RCert.splitP 3 78 (RCert.splitP 3 74 (RCert.splitP 3 72 (RCert.splitP 3 71 (RCert.splitP 3 70 (RCert.splitE 3 1 (RCert.empty 3) RCert.low) (RCert.noprime 3)) RCert.up) (RCert.noprime 3)) (RCert.splitP 3 77 (RCert.noprime 3) (RCert.splitE 3 1 (RCert.empty 3) RCert.up))) (RCert.noprime 3)) (RCert.splitP 3 81 (RCert.noprime 3) RCert.up)))) (RCert.noprime 3)) (RCert.splitP 3 95 (RCert.noprime 3) RCert.up))))))) (RCert.splitE 0 5 (RCert.empty 0) (RCert.splitE 2 4 (RCert.splitP 3 3219 (RCert.splitP 3 3216 (RCert.forced 2 3221) (RCert.noprime 3)) (RCert.splitP 3 3220 RCert.up (RCert.splitP 3 3227 (RCert.noprime 3) (RCert.forced 2 3221)))) (RCert.splitE 2 5 (RCert.empty 2) (RCert.splitE 0 6 (RCert.splitP 3 1091 (RCert.splitP 3 1090 (RCert.forced 0 1093) (RCert.noprime 3)) (RCert.splitP 3 1092 RCert.up (RCert.splitP 3 1095 (RCert.noprime 3) (RCert.forced 0 1093)))) (RCert.splitE 0 7 (RCert.empty 0) (RCert.splitE 2 6 (RCert.splitP 3 41 (RCert.splitP 3 40 (RCert.forced 2 43) (RCert.noprime 3)) (RCert.splitP 3 42 (RCert.splitE 3 1 (RCert.empty 3) (RCert.forced 2 45319)) (RCert.splitP 3 45 (RCert.noprime 3) (RCert.forced 2 43)))) (RCert.splitE 2 7 (RCert.empty 2) (RCert.splitP 3 45 (RCert.splitP 3 42 RCert.low (RCert.noprime 3)) (RCert.splitP 3 93 (RCert.splitP 3 88 RCert.low (RCert.noprime 3)) (RCert.splitP 3 95 (RCert.noprime 3) (RCert.splitP 3 193 (RCert.splitP 3 192 (RCert.splitP 3 144 (RCert.splitP 3 138 (RCert.splitP 3 117 (RCert.splitP 3 112 (RCert.splitP 3 104 (RCert.splitP 3 102 (RCert.splitP 3 99 (RCert.splitP 3 96 RCert.low (RCert.noprime 3)) RCert.up) (RCert.noprime 3)) (RCert.splitP 3 105 (RCert.noprime 3) RCert.up)) (RCert.noprime 3)) (RCert.splitP 3 125 (RCert.noprime 3) RCert.up)) (RCert.noprime 3)) (RCert.splitP 3 147 (RCert.noprime 3) RCert.up)) (RCert.noprime 3)) (RCert.splitP 3 195 (RCert.noprime 3) RCert.up))))))))))))))))) (RCert.splitE 0 2 (RCert.forced 0 13) (RCert.splitE 0 3 (RCert.empty 0) RCert.low)))))

set_option maxRecDepth 100000 in
theorem cert_3_5_11_ok : checkR [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩] cert_3_5_11 = true := by decide

theorem test_3_5_11_s (a b c S d : Nat) (hs : LibPrimePow.Prime (S + 1)) (hS22 : 22 ≤ S) (hSe : ∃ t, S = 2 * t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd1 : 1 ≤ d) : ¬ Perf [(2, a), (4, b), (10, c), (S, d)] :=
  not_perfect_range _ _ cert_3_5_11 cert_3_5_11_ok
    ⟨⟨Nat.le_refl _, Nat.le_refl _, ha, trivial⟩, ⟨Nat.le_refl _, Nat.le_refl _, hb, trivial⟩,
     ⟨Nat.le_refl _, Nat.le_refl _, hc, trivial⟩, ⟨hS22, trivial, hd1, trivial⟩, trivial⟩
    ⟨LibASigOrdPar.p3, LibAPerfDvd.p5, LibASigOrdPar.p11, hs, trivial⟩
    ⟨(by decide : 2 < 4), (by decide : 4 < 10), Nat.lt_of_lt_of_le (by decide : 10 < 22) hS22, trivial⟩
    ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨5, rfl⟩, hSe, trivial⟩

end LibABoxRange

#print axioms LibABoxRange.sg_mono
#print axioms LibABoxRange.low_entry
#print axioms LibABoxRange.up_entry
#print axioms LibABoxRange.admR_true
#print axioms LibABoxRange.allOut_false
#print axioms LibABoxRange.not_prime_compF
#print axioms LibABoxRange.leSubOfAdd
#print axioms LibABoxRange.checkR_sound
#print axioms LibABoxRange.not_perfect_range
#print axioms LibABoxRange.test_3_5_11_s

#print axioms LibABoxRange.sg_horner
#print axioms LibABoxRange.low_list
#print axioms LibABoxRange.up_list
#print axioms LibABoxRange.inR_nth
#print axioms LibABoxRange.upd_in
#print axioms LibABoxRange.len_R
#print axioms LibABoxRange.chain_nth
#print axioms LibABoxRange.firstDiv_spec
#print axioms LibABoxRange.addSubCancel
#print axioms LibABoxRange.le_of_blt_false
#print axioms LibABoxRange.cert_3_5_11_ok
