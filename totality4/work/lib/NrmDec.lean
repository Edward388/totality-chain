/-
  lib/NrmDec.lean — T46 shared library (G2432, for agent1 T48 (computing a(n) of the CM form)):
  a Boolean decision procedure for normalization (lib/Normalize.Nrm) modulo d = e + 1.
    rmod          residue of an integer in 0 … e (computable, core Nat %)
    rmod_spec     rmod e z ≤ e and z = rmod e z + (e + 1) t
    sqB_sound     sqB e r = true ⇒ r is a square mod e + 1
    sqB_complete  z a square mod e + 1 ⇒ sqB e (rmod e z) = true
    nrmB_iff      nrmB e K β = true ↔ Nrm (e + 1) K β
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Normalize

namespace LibNrmDec
open LibInt LibGcd LibNormPiA LibPowCover LibResNorm LibSignTable LibNormalize

def rmod (e : Nat) : Int → Nat
  | Int.ofNat n => n % (e + 1)
  | Int.negSucc n => e - n % (e + 1)

theorem sub_of_add : ∀ m j : Nat, (m + j) - m = j
  | 0, j => Nat.zero_add j
  | m + 1, j => by
    show (m + 1 + j) - (m + 1) = j
    rw [show m + 1 + j = (m + j) + 1 by lib_nat, Nat.succ_sub_succ]
    exact sub_of_add m j

theorem rmod_spec (e : Nat) : ∀ z : Int, rmod e z ≤ e ∧ ∃ t : Int, z = (rmod e z : Int) + ((e + 1 : Nat) : Int) * t
  | Int.ofNat n => by
    have hm : n % (e + 1) = LibMod.md (e + 1) n := LibNatMod.mod_eq_md (Nat.succ_pos e) n
    refine ⟨?_, ⟨(LibMod.dv (e + 1) n : Int), ?_⟩⟩
    · show n % (e + 1) ≤ e
      rw [hm]; exact Nat.le_of_lt_succ (LibMod.md_lt (Nat.succ_pos e) n)
    · show ((n : Nat) : Int) = ((n % (e + 1) : Nat) : Int) + ((e + 1 : Nat) : Int) * (LibMod.dv (e + 1) n : Int)
      rw [hm]
      have hs := LibMod.spec (e + 1) n
      have h2 : ((n : Nat) : Int) = (((e + 1) * LibMod.dv (e + 1) n + LibMod.md (e + 1) n : Nat) : Int) :=
        congrArg Int.ofNat hs
      rw [h2]
      show (((e + 1 : Nat) : Int) * (LibMod.dv (e + 1) n : Int) + (LibMod.md (e + 1) n : Int)) = _
      lib_int
  | Int.negSucc n => by
    have hm : n % (e + 1) = LibMod.md (e + 1) n := LibNatMod.mod_eq_md (Nat.succ_pos e) n
    have hlt : LibMod.md (e + 1) n ≤ e := Nat.le_of_lt_succ (LibMod.md_lt (Nat.succ_pos e) n)
    obtain ⟨j, hj⟩ := Nat.le.dest hlt
    have hr : rmod e (Int.negSucc n) = j := by
      show e - n % (e + 1) = j
      have h0 := sub_of_add (LibMod.md (e + 1) n) j
      rw [hj] at h0
      rw [hm]; exact h0
    rw [hr]
    refine ⟨by rw [← hj]; exact Nat.le_add_left j _, ⟨-(LibMod.dv (e + 1) n : Int) - 1, ?_⟩⟩
    have hs := LibMod.spec (e + 1) n
    have h2 : ((n : Nat) : Int) = (((e + 1) * LibMod.dv (e + 1) n + LibMod.md (e + 1) n : Nat) : Int) :=
      congrArg Int.ofNat hs
    have h3 : ((e + 1 : Nat) : Int) = ((LibMod.md (e + 1) n + j + 1 : Nat) : Int) :=
      congrArg Int.ofNat (by rw [hj])
    have h3' : ((e + 1 : Nat) : Int) = (LibMod.md (e + 1) n : Int) + (j : Int) + 1 := h3
    show -(((n : Nat) : Int) + 1) = _
    rw [h2]
    show -((((e + 1 : Nat) : Int) * (LibMod.dv (e + 1) n : Int) + (LibMod.md (e + 1) n : Int)) + 1) =
      (j : Int) + ((e + 1 : Nat) : Int) * (-(LibMod.dv (e + 1) n : Int) - 1)
    rw [h3']
    lib_int

/-- r (in 0 … e) is a square mod e + 1: some s ≤ e has e + 1 ∣ s² + (e + 1 − r). -/
def sqB (e r : Nat) : Bool := anyB (fun s => Nat.beq ((s * s + (e + 1 - r)) % (e + 1)) 0) (e + 1)

def nrmB (e : Nat) (K : Int) (β : Int × Int) : Bool :=
  !(Nat.beq (rmod e (rho K β)) 0) && sqB e (rmod e (rho K β))

theorem sub_cast {r e : Nat} (h : r ≤ e) : ∃ j : Nat, (e + 1 - r) = j + 1 ∧ r + (j + 1) = e + 1 := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  refine ⟨j, ?_, by rw [← hj]; lib_nat⟩
  rw [← hj, show r + j + 1 = r + (j + 1) by lib_nat]; exact sub_of_add r (j + 1)

theorem sqB_sound (e r : Nat) (hr : r ≤ e) (h : sqB e r = true) : Sq (e + 1) (r : Int) := by
  obtain ⟨s, _, hs⟩ := anyB_sound _ (e + 1) h
  obtain ⟨j, hj, hrj⟩ := sub_cast hr
  have hs' : (s * s + (e + 1 - r)) % (e + 1) = 0 := LibMod.beq_true hs
  rw [hj] at hs'
  obtain ⟨c, hc⟩ := mod_dvd (Nat.succ_pos e) hs'
  refine ⟨(s : Int), (c : Int) - 1, ?_⟩
  have e1 : ((s * s + (j + 1) : Nat) : Int) = (((e + 1) * c : Nat) : Int) := congrArg Int.ofNat hc
  have e2 : ((r + (j + 1) : Nat) : Int) = ((e + 1 : Nat) : Int) := congrArg Int.ofNat hrj
  have e3 : (s : Int) * (s : Int) - (r : Int) = ((s * s + (j + 1) : Nat) : Int) - ((r + (j + 1) : Nat) : Int) := by
    show (s : Int) * (s : Int) - (r : Int) = ((s : Int) * (s : Int) + ((j : Int) + 1)) - ((r : Int) + ((j : Int) + 1))
    lib_int
  rw [e3, e1, e2]
  show ((e + 1 : Nat) : Int) * (c : Int) - ((e + 1 : Nat) : Int) = _
  lib_int

theorem sqB_complete (e : Nat) (z : Int) (r : Nat) (hr : r ≤ e) (t : Int)
    (ht : z = (r : Int) + ((e + 1 : Nat) : Int) * t) (h : Sq (e + 1) z) : sqB e r = true := by
  obtain ⟨s, c, hc⟩ := h
  obtain ⟨hrs, ts, hts⟩ := rmod_spec e s
  obtain ⟨j, hj, hrj⟩ := sub_cast hr
  generalize hS : rmod e s = σ at hrs hts
  -- e + 1 ∣ σ² + (j + 1) in Nat
  have hI : IDv ((e + 1 : Nat) : Int) (((σ * σ + (j + 1) : Nat) : Int)) := by
    refine ⟨c + t + 1 - (2 * (σ : Int) * ts + ((e + 1 : Nat) : Int) * (ts * ts)), ?_⟩
    have e2 : ((r + (j + 1) : Nat) : Int) = ((e + 1 : Nat) : Int) := congrArg Int.ofNat hrj
    have e2' : (r : Int) + ((j : Int) + 1) = ((e + 1 : Nat) : Int) := e2
    have ej : ((j : Int) + 1) = ((e + 1 : Nat) : Int) - (r : Int) := by rw [← e2']; lib_int
    show (σ : Int) * (σ : Int) + ((j : Int) + 1) = _
    rw [ej]
    have es : (σ : Int) * (σ : Int) = s * s - 2 * (σ : Int) * (((e + 1 : Nat) : Int) * ts) - (((e + 1 : Nat) : Int) * ts) * (((e + 1 : Nat) : Int) * ts) := by
      rw [hts]; lib_int
    have ez : (r : Int) = z - ((e + 1 : Nat) : Int) * t := by rw [ht]; lib_int
    rw [es, ez]
    have esz : s * s = (s * s - z) + z := by lib_int
    rw [esz, hc]; lib_int
  have hN : (e + 1) ∣ σ * σ + (j + 1) := idv_natAbs hI
  have h0 : (σ * σ + (j + 1)) % (e + 1) = 0 := dvd_mod (Nat.succ_pos e) hN
  show anyB _ (e + 1) = true
  exact any_of σ (Nat.lt_succ_of_le hrs) (by rw [hj]; rw [h0]; rfl)
where
  any_of {f : Nat → Bool} : ∀ {n : Nat} (x : Nat), x < n → f x = true → anyB f n = true
    | 0, x, hx, _ => absurd hx (Nat.not_succ_le_zero x)
    | n + 1, x, hx, hf => by
      show (f n || anyB f n) = true
      cases Nat.decEq x n with
      | isTrue e => rw [← e, hf]; rfl
      | isFalse ne =>
        have : x < n := by
          cases Nat.lt_or_ge x n with
          | inl l => exact l
          | inr g => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ hx) g) ne
        rw [any_of x this hf]
        cases f n <;> rfl

theorem not_beq {a : Nat} (h : (!(Nat.beq a 0)) = true) : a ≠ 0 := fun e => by
  rw [e] at h; exact Bool.noConfusion h

theorem small_zero {r e : Nat} (hr : r ≤ e) (h : (e + 1) ∣ r) : r = 0 := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero => exact hc
  | succ c =>
    exfalso
    have : e + 1 ≤ r := by rw [hc]; exact Nat.le_add_left (e + 1) ((e + 1) * c)
    exact Nat.not_succ_le_self e (Nat.le_trans this hr)

theorem core (e : Nat) (z : Int) (r : Nat) (hr : r ≤ e) (t : Int) (ht : z = (r : Int) + ((e + 1 : Nat) : Int) * t) :
    (!(Nat.beq r 0) && sqB e r) = true ↔ (¬ IDv ((e + 1 : Nat) : Int) z ∧ Sq (e + 1) z) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := and_split h
    refine ⟨fun ⟨c, hc⟩ => not_beq h1 ?_, ?_⟩
    · have hI : IDv ((e + 1 : Nat) : Int) (r : Int) := ⟨c - t, by
        have : (r : Int) = z - ((e + 1 : Nat) : Int) * t := by rw [ht]; lib_int
        rw [this, hc]; lib_int⟩
      exact small_zero hr (idv_natAbs hI)
    · exact sq_congr (sqB_sound e r hr h2) ⟨-t, by rw [ht]; lib_int⟩
  · intro ⟨h1, h2⟩
    rw [sqB_complete e z r hr t ht h2]
    cases hb : Nat.beq r 0 with
    | false => rfl
    | true =>
      exfalso
      have h0 : r = 0 := LibMod.beq_true hb
      apply h1
      refine ⟨t, ?_⟩
      rw [ht, h0]
      show (0 : Int) + ((e + 1 : Nat) : Int) * t = _
      lib_int

/-- **The decision procedure is correct.** -/
theorem nrmB_iff (e : Nat) (K : Int) (β : Int × Int) : nrmB e K β = true ↔ Nrm (e + 1) K β := by
  obtain ⟨hr, t, ht⟩ := rmod_spec e (rho K β)
  exact core e (rho K β) (rmod e (rho K β)) hr t ht

/-- sanity check at d = 163: 1 is normalized, −1 is not. -/
theorem ex163 : nrmB 162 41 (1, 0) = true ∧ nrmB 162 41 (-1, 0) = false := by decide +kernel

end LibNrmDec

#print axioms LibNrmDec.sub_of_add
#print axioms LibNrmDec.rmod_spec
#print axioms LibNrmDec.sqB_sound
#print axioms LibNrmDec.sqB_complete
#print axioms LibNrmDec.nrmB_iff
#print axioms LibNrmDec.ex163

#print axioms LibNrmDec.sub_cast
#print axioms LibNrmDec.not_beq
#print axioms LibNrmDec.small_zero
#print axioms LibNrmDec.core
