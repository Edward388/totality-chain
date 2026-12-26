/-
  lib/acc/AccLowDeriv.lean — T46 shared library, P vs NP cell 5' (round 1127). Differencing an XOR of 0/1-weight
  MOD_3 gates along one input j < n: each gate containing j becomes a gate on its other inputs with the differenced
  table dl t (gate_d), gates without j drop out (zero table tz0), the whole XOR differences gate by gate (xs_d), and
  the subset XOR over j :: L is the subset XOR over L of the difference (subXL_upd). Hence if the gate XOR has
  degree below T + 1, its difference along j has degree below T (lowD_deriv).
    tz0, ev_tz0, cntS_ext, xs_ext, xs_ign, subXL_ext, upd_comm, subXL_upd, beq_f_ne, gate_d, xor4, xs_d, lowD_deriv
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFacetLow
namespace LibAccLowDeriv
set_option autoImplicit false
open LibAccDelta3 (T3 dl)
open LibAccSubXor (ev rot ev_dl upd bself)
open LibAccSubXorTop (xsF)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd Pm subXL cntL subXL_congr subXL_zero subXL_xor cnt_split cntS_off ign_cnt upd_ne upd_eq mem_cons_f beqT)
open LibAccFacetLow (LowD)

/-- The zero table. -/
def tz0 : T3 := ⟨false, false, false⟩

theorem ev_tz0 : ∀ w, ev tz0 w = false
  | 0 => rfl
  | w + 1 => ev_tz0 w

theorem cntS_ext (P : Nat → Bool) (y y' : Nat → Bool) (h : ∀ k, y k = y' k) : ∀ n, cntS P y n = cntS P y' n
  | 0 => rfl
  | n + 1 => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS P y' n + cond (P n && y' n) 1 0
    rw [cntS_ext P y y' h n, h n]

theorem xs_ext (S : Nat → Nat → Bool) (t : Nat → T3) (n : Nat) (y y' : Nat → Bool) (h : ∀ k, y k = y' k) :
    ∀ r, xsF (fun g z => ev (t g) (cntS (S g) z n)) r y = xsF (fun g z => ev (t g) (cntS (S g) z n)) r y'
  | 0 => rfl
  | r + 1 => by
    show xor (xsF (fun g z => ev (t g) (cntS (S g) z n)) r y) (ev (t r) (cntS (S r) y n))
      = xor (xsF (fun g z => ev (t g) (cntS (S g) z n)) r y') (ev (t r) (cntS (S r) y' n))
    rw [xs_ext S t n y y' h r, cntS_ext (S r) y y' h n]

theorem xs_ign (S : Nat → Nat → Bool) (t : Nat → T3) (n j : Nat) (hS : ∀ g, S g j = false)
    (y y' : Nat → Bool) (h : ∀ k, k ≠ j → y k = y' k) :
    ∀ r, xsF (fun g z => ev (t g) (cntS (S g) z n)) r y = xsF (fun g z => ev (t g) (cntS (S g) z n)) r y'
  | 0 => rfl
  | r + 1 => by
    show xor (xsF (fun g z => ev (t g) (cntS (S g) z n)) r y) (ev (t r) (cntS (S r) y n))
      = xor (xsF (fun g z => ev (t g) (cntS (S g) z n)) r y') (ev (t r) (cntS (S r) y' n))
    rw [xs_ign S t n j hS y y' h r, ign_cnt (S r) j (hS r) y y' h n]

theorem subXL_ext (F : (Nat → Bool) → Bool) (hF : ∀ y y' : Nat → Bool, (∀ k, y k = y' k) → F y = F y') :
    ∀ (L : List Nat) (x x' : Nat → Bool), (∀ k, x k = x' k) → subXL L F x = subXL L F x'
  | [], x, x', h => hF x x' h
  | i :: L, x, x', h => by
    show xor (subXL L F (upd x i false)) (subXL L F (upd x i true)) = xor (subXL L F (upd x' i false)) (subXL L F (upd x' i true))
    have e : ∀ v, subXL L F (upd x i v) = subXL L F (upd x' i v) := fun v =>
      subXL_ext F hF L _ _ (fun k => by show cond (Nat.beq k i) v (x k) = cond (Nat.beq k i) v (x' k); rw [h k])
    rw [e false, e true]

theorem upd_comm (x : Nat → Bool) (i j : Nat) (v w : Bool) (hij : j ≠ i) (k : Nat) :
    upd (upd x j v) i w k = upd (upd x i w) j v k := by
  show cond (Nat.beq k i) w (cond (Nat.beq k j) v (x k)) = cond (Nat.beq k j) v (cond (Nat.beq k i) w (x k))
  cases a : Nat.beq k i
  · rfl
  · cases b : Nat.beq k j
    · rfl
    · exact absurd ((beqT k j b).symm.trans (beqT k i a)) hij

theorem subXL_upd (F : (Nat → Bool) → Bool) (hF : ∀ y y' : Nat → Bool, (∀ k, y k = y' k) → F y = F y') (j : Nat) (v : Bool) :
    ∀ (L : List Nat), memB L j = false → ∀ x : Nat → Bool, subXL L F (upd x j v) = subXL L (fun y => F (upd y j v)) x
  | [], _, _ => rfl
  | i :: L, h, x => by
    obtain ⟨n1, n2⟩ := mem_cons_f i L j h
    show xor (subXL L F (upd (upd x j v) i false)) (subXL L F (upd (upd x j v) i true))
      = xor (subXL L (fun y => F (upd y j v)) (upd x i false)) (subXL L (fun y => F (upd y j v)) (upd x i true))
    have e : ∀ w, subXL L F (upd (upd x j v) i w) = subXL L (fun y => F (upd y j v)) (upd x i w) := fun w => by
      rw [← subXL_upd F hF j v L n2 (upd x i w)]
      exact subXL_ext F hF L _ _ (fun k => upd_comm x i j v w n1 k)
    rw [e false, e true]

theorem beq_f_ne (k j : Nat) (h : Nat.beq k j = false) : k ≠ j := by
  intro e; rw [e, bself] at h; exact Bool.noConfusion h

/-- **One gate, one direction**: the difference of a MOD_3 gate along input j < n. -/
theorem gate_d (P : Nat → Bool) (t : T3) (j n : Nat) (hj : j < n) (y : Nat → Bool) :
    xor (ev t (cntS P (upd y j false) n)) (ev t (cntS P (upd y j true) n))
      = ev (cond (P j) (dl t) tz0) (cntS (Pm [j] P) y n) := by
  cases hP : P j
  · rw [ign_cnt P j hP (upd y j false) (upd y j true) (fun k hk => by rw [upd_ne y j k false hk, upd_ne y j k true hk]) n]
    show _ = ev tz0 (cntS (Pm [j] P) y n)
    rw [ev_tz0]; cases ev t (cntS P (upd y j true) n) <;> rfl
  · have hm : ∀ k, memB [j] k = true → P k = true ∧ k < n := fun k hk => by
      have hk' : (Nat.beq k j || false) = true := hk
      rw [Bool.or_false] at hk'
      rw [beqT k j hk']; exact ⟨hP, hj⟩
    have hoff : ∀ v, ∀ k, memB [j] k = false → upd y j v k = y k := fun v k hk => by
      have hk' : (Nat.beq k j || false) = false := hk
      rw [Bool.or_false] at hk'
      exact upd_ne y j k v (beq_f_ne k j hk')
    have h0 : cntS P (upd y j false) n = cntS (Pm [j] P) y n := by
      rw [cnt_split (upd y j false) n [j] P rfl hm, cntS_off P [j] _ y (hoff false) n]
      show _ + (cond (upd y j false j) 1 0 + 0) = _
      rw [upd_eq]; rfl
    have h1 : cntS P (upd y j true) n = cntS (Pm [j] P) y n + 1 := by
      rw [cnt_split (upd y j true) n [j] P rfl hm, cntS_off P [j] _ y (hoff true) n]
      show _ + (cond (upd y j true j) 1 0 + 0) = _
      rw [upd_eq]; rfl
    rw [h0, h1]
    exact (ev_dl _ t).symm

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **The difference of the whole gate XOR along j** is the XOR of the differenced gates. -/
theorem xs_d (S : Nat → Nat → Bool) (t : Nat → T3) (j n : Nat) (hj : j < n) (y : Nat → Bool) : ∀ r,
    xor (xsF (fun g z => ev (t g) (cntS (S g) z n)) r (upd y j false)) (xsF (fun g z => ev (t g) (cntS (S g) z n)) r (upd y j true))
      = xsF (fun g z => ev (cond (S g j) (dl (t g)) tz0) (cntS (Pm [j] (S g)) z n)) r y
  | 0 => rfl
  | r + 1 => by
    show xor (xor (xsF (fun g z => ev (t g) (cntS (S g) z n)) r (upd y j false)) (ev (t r) (cntS (S r) (upd y j false) n)))
        (xor (xsF (fun g z => ev (t g) (cntS (S g) z n)) r (upd y j true)) (ev (t r) (cntS (S r) (upd y j true) n)))
      = xor (xsF (fun g z => ev (cond (S g j) (dl (t g)) tz0) (cntS (Pm [j] (S g)) z n)) r y)
          (ev (cond (S r j) (dl (t r)) tz0) (cntS (Pm [j] (S r)) y n))
    rw [← xs_d S t j n hj y r, ← gate_d (S r) (t r) j n hj y, xor4]

/-- **Differencing lowers the degree threshold**: if the gate XOR has degree below T + 1, its difference along an
  input j < n (gates containing j, each on its other inputs with the differenced table) has degree below T. -/
theorem lowD_deriv (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (j : Nat) (hj : j < n)
    (hD : LowD n r (T + 1) S t) : LowD n r T (fun g => Pm [j] (S g)) (fun g => cond (S g j) (dl (t g)) tz0) := by
  intro L x hnd hlt hT
  have hF : ∀ y y' : Nat → Bool, (∀ k, y k = y' k) →
      xsF (fun g z => ev (t g) (cntS (S g) z n)) r y = xsF (fun g z => ev (t g) (cntS (S g) z n)) r y' :=
    fun y y' h => xs_ext S t n y y' h r
  cases hm : memB L j
  · have nd' : nd (j :: L) = true := by
      show (!memB L j && nd L) = true
      rw [hm, hnd]; rfl
    have lt' : ∀ k, memB (j :: L) k = true → k < n := fun k hk => by
      have hk' : (Nat.beq k j || memB L k) = true := hk
      cases a : Nat.beq k j
      · rw [a, Bool.false_or] at hk'; exact hlt k hk'
      · rw [beqT k j a]; exact hj
    have z : xor (subXL L (xsF (fun g z => ev (t g) (cntS (S g) z n)) r) (upd x j false))
        (subXL L (xsF (fun g z => ev (t g) (cntS (S g) z n)) r) (upd x j true)) = false :=
      hD (j :: L) x nd' lt' (Nat.succ_le_succ hT)
    rw [subXL_upd _ hF j false L hm x, subXL_upd _ hF j true L hm x, ← subXL_xor] at z
    exact Eq.trans (subXL_congr L _ _ x (fun y _ => (xs_d S t j n hj y r).symm)) z
  · refine subXL_zero _ j (fun y y' h => xs_ign (fun g => Pm [j] (S g)) _ n j (fun g => ?_) y y' h r) L hm x
    show (S g j && !(Nat.beq j j || false)) = false
    rw [bself]; cases S g j <;> rfl

end LibAccLowDeriv

#print axioms LibAccLowDeriv.ev_tz0
#print axioms LibAccLowDeriv.cntS_ext
#print axioms LibAccLowDeriv.xs_ext
#print axioms LibAccLowDeriv.xs_ign
#print axioms LibAccLowDeriv.subXL_ext
#print axioms LibAccLowDeriv.upd_comm
#print axioms LibAccLowDeriv.subXL_upd
#print axioms LibAccLowDeriv.beq_f_ne
#print axioms LibAccLowDeriv.gate_d
#print axioms LibAccLowDeriv.xor4
#print axioms LibAccLowDeriv.xs_d
#print axioms LibAccLowDeriv.lowD_deriv
