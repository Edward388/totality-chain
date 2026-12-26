/-
  T330 piece 2936. found/Pnp2936 -- cell 3, step C3-3: the conditions of dec_ff from one bound on the moduli.
  The moduli of the fold in AccSumFold (msOf Gl Bd D N) are all positive (ms_pos). If every modulus is at most B,
  then B B < 2^W, B + B <= 2^W and S + 2 B + 1 < 2^W give the two size conditions of dec_ff (Pnp2935): Fits W 0 for
  the reversed list and tOf S Ms < 2^W (conds_of).
    * AllLe, ms_pos, revN_pos, revN_le, fits_of, offs_le, dv_le, t_le, conds_of.
  CIC dependence: none.
-/
import found.Pnp2935
import lib.acc.AccSymClosedMD
namespace Found.Pnp2936
set_option autoImplicit false
open Found.Pnp2923 (offs AllPos)
open Found.Pnp2928 (revN)
open Found.Pnp2934 (Fits)
open Found.Pnp2935 (tOf)

/-- every entry is at most B. -/
def AllLe (B : Nat) : List Nat -> Prop
  | [] => True
  | M :: Ms => M <= B /\ AllLe B Ms

/-- **The moduli of the fold are positive.** -/
theorem ms_pos : forall (Gl : LibAccTopMajC.GL) (Bd : List (Nat × Nat)) (D N : Nat),
    AllPos (LibAccSumFold.msOf Gl Bd D N)
  | [], _, _, _ => True.intro
  | (_, k, _, _) :: Gl, _, _, _ => ⟨LibAccTopSum.sqNat_pos (Nat.zero_lt_succ k) _, ms_pos Gl _ _ _⟩

theorem revN_pos : forall (l a : List Nat), AllPos l -> AllPos a -> AllPos (revN l a)
  | [], _, _, ha => ha
  | _ :: l, _, ⟨h, hl⟩, ha => revN_pos l _ hl ⟨h, ha⟩

theorem revN_le (B : Nat) : forall (l a : List Nat), AllLe B l -> AllLe B a -> AllLe B (revN l a)
  | [], _, _, ha => ha
  | _ :: l, _, ⟨h, hl⟩, ha => revN_le B l _ hl ⟨h, ha⟩

/-- **Fits from one bound.** -/
theorem fits_of (W B : Nat) (hBB : B * B < 2 ^ W) (h2 : B + B <= 2 ^ W) :
    forall (p : Nat) (Ms : List Nat), p <= B -> AllPos Ms -> AllLe B Ms -> Fits W p Ms
  | _, [], _, _, _ => True.intro
  | _, M :: Ms, hp, ⟨h0, hP⟩, ⟨hM, hL⟩ =>
    ⟨h0, Nat.le_trans (Nat.add_le_add hM hM) h2,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hp (Nat.le_trans (Nat.sub_le M 1) hM)) hBB,
      fits_of W B hBB h2 M Ms hM hP hL⟩

theorem offs_le (B : Nat) : forall (Ms : List Nat), AllLe B Ms -> offs Ms <= B
  | [], _ => Nat.zero_le B
  | _ :: _, ⟨h, _⟩ => h

theorem dv_le (A : Nat) : LibMod.dv 2 A <= A := by
  have s := LibMod.spec 2 A
  have h1 : LibMod.dv 2 A <= LibMod.dv 2 A + LibMod.dv 2 A := Nat.le_add_right _ _
  have h2 : LibMod.dv 2 A + LibMod.dv 2 A <= 2 * LibMod.dv 2 A + LibMod.md 2 A := by
    rw [Nat.two_mul]; exact Nat.le_add_right _ _
  have h := Nat.le_trans h1 h2
  rw [← s] at h
  exact h

theorem t_le (S B : Nat) (Ms : List Nat) (h : AllLe B Ms) : tOf S Ms <= S + 2 * B + 1 :=
  Nat.add_le_add_right (Nat.le_trans (dv_le _) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (offs_le B Ms h)) S)) 1

/-- **The size conditions of dec_ff from one bound on the moduli.** -/
theorem conds_of (W B S : Nat) (Ms : List Nat) (hP : AllPos Ms) (hL : AllLe B Ms) (hBB : B * B < 2 ^ W)
    (h2 : B + B <= 2 ^ W) (hS : S + 2 * B + 1 < 2 ^ W) :
    Fits W 0 (revN Ms []) /\ tOf S Ms < 2 ^ W :=
  ⟨fits_of W B hBB h2 0 _ (Nat.zero_le B) (revN_pos Ms [] hP True.intro) (revN_le B Ms [] hL True.intro),
    Nat.lt_of_le_of_lt (t_le S B Ms hL) hS⟩

end Found.Pnp2936

#print axioms Found.Pnp2936.ms_pos
#print axioms Found.Pnp2936.revN_pos
#print axioms Found.Pnp2936.revN_le
#print axioms Found.Pnp2936.fits_of
#print axioms Found.Pnp2936.offs_le
#print axioms Found.Pnp2936.dv_le
#print axioms Found.Pnp2936.t_le
#print axioms Found.Pnp2936.conds_of
