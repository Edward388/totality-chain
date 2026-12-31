/-
  T330 piece 3302. found/Pnp3302 -- chain 3, step C3-7 s4 (18t-11a): the layer modulus kAt R ps kd l of window 4's
  layered circuit (AccToLCGL) as a TL term. Layer 0 has modulus kd; layer l + 1 has modulus nthD ps (md (R + 1) l)
  when md (R + 1) l < R, else kd. kAtT reads l by natcase and uses modT (Pnp3053) and nthNT (Pnp3046); the two list
  readers agree (nthD_eq), so den (kAtT …) is kAt of the meanings (den_kAtT).
    * drop_nil, nth_nil, nthD_eq, kAtT, den_kAtT.
  CIC dependence: none.
-/
import found.Pnp3053
import found.Pnp3046
import found.Pnp2987
import lib.acc.AccToLCGL
namespace Found.Pnp3302
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (bltT den_blt)
open Found.Pnp2987 (ren wk1 den_wk1)
open Found.Pnp3046 (nthNT den_nthNT)
open Found.Pnp3053 (modT den_modT)

theorem drop_nil : forall i : Nat, Found.Pnp3046.dropD [] i = []
  | 0 => rfl
  | i + 1 => by
    show lcase [] (fun _ tl => tl) (Found.Pnp3046.dropD [] i) = []
    rw [drop_nil i]
    rfl

theorem nth_nil (i : Nat) : Found.Pnp3046.nthD [] i = 0 := by
  show lcase 0 (fun x _ => x) (Found.Pnp3046.dropD [] i) = 0
  rw [drop_nil i]
  rfl

/-- the TL list reader agrees with window 4's nthD. -/
theorem nthD_eq : forall (a : List Nat) (i : Nat), Found.Pnp3046.nthD a i = LibAccPrimeList.nthD a i
  | [], 0 => rfl
  | [], i + 1 => (nth_nil (i + 1))
  | _ :: _, 0 => rfl
  | x :: l, i + 1 => (Found.Pnp3046.nth_cons x l i).trans (nthD_eq l i)

variable {G : List Ty}

/-- the layer modulus as a TL term. -/
def kAtT (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd : Tm G .nat) (l : Tm G .nat) : Tm G .nat :=
  .natcase l kd
    (.ite (bltT (modT (.var .z) (.succ (ren R (wk1 .nat)))) (ren R (wk1 .nat)))
      (nthNT (ren ps (wk1 .nat)) (modT (.var .z) (.succ (ren R (wk1 .nat)))))
      (ren kd (wk1 .nat)))

theorem den_kAtT (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd : Tm G .nat) (l : Tm G .nat) (r : Env G) :
    den (kAtT R ps kd l) r = LibAccToLCGL.kAt (den R r) (den ps r) (den kd r) (den l r) := by
  unfold kAtT
  generalize hl : den l r = L
  cases L with
  | zero =>
    show ncase (den kd r) _ (den l r) = _
    rw [hl]; rfl
  | succ j =>
    show ncase (den kd r) _ (den l r) = _
    rw [hl]
    have hm : den (modT (.var .z) (.succ (ren R (wk1 .nat)))) (Env.cons j r) = LibMod.md (Nat.succ (den R r)) j :=
      (den_modT (.var .z) (.succ (ren R (wk1 .nat))) (Env.cons j r) (Nat.succ_pos (den (ren R (wk1 .nat)) (Env.cons j r)))).trans
        (congrArg (fun x : Nat => LibMod.md (Nat.succ x) j) (den_wk1 .nat R r j))
    have e1 : den (ren R (wk1 .nat)) (Env.cons j r) = den R r := den_wk1 .nat R r j
    have e2 : den (ren ps (wk1 .nat)) (Env.cons j r) = den ps r := den_wk1 .nat ps r j
    have e3 : den (ren kd (wk1 .nat)) (Env.cons j r) = den kd r := den_wk1 .nat kd r j
    have hX : Found.Pnp3046.nthD (den (ren ps (wk1 .nat)) (Env.cons j r)) (den (modT (.var .z) (.succ (ren R (wk1 .nat)))) (Env.cons j r)) =
        LibAccPrimeList.nthD (den ps r) (LibMod.md (Nat.succ (den R r)) j) :=
      (congr (congrArg Found.Pnp3046.nthD e2) hm).trans (nthD_eq _ _)
    have hB : Nat.blt (den (modT (.var .z) (.succ (ren R (wk1 .nat)))) (Env.cons j r)) (den (ren R (wk1 .nat)) (Env.cons j r)) =
        Nat.blt (LibMod.md (Nat.succ (den R r)) j) (den R r) := congr (congrArg Nat.blt hm) e1
    show bite _ _ (den (bltT (modT (.var .z) (.succ (ren R (wk1 .nat)))) (ren R (wk1 .nat))) (Env.cons j r)) = _
    rw [den_blt]
    show bite (Found.Pnp3046.nthD (den (ren ps (wk1 .nat)) (Env.cons j r)) (den (modT (.var .z) (.succ (ren R (wk1 .nat)))) (Env.cons j r)))
      (den (ren kd (wk1 .nat)) (Env.cons j r))
      (Nat.blt (den (modT (.var .z) (.succ (ren R (wk1 .nat)))) (Env.cons j r)) (den (ren R (wk1 .nat)) (Env.cons j r))) = _
    refine (congr (congr (congrArg bite hX) e3) hB).trans ?_
    show _ = (match Nat.blt (LibMod.md (Nat.succ (den R r)) j) (den R r) with
      | true => LibAccPrimeList.nthD (den ps r) (LibMod.md (Nat.succ (den R r)) j)
      | false => den kd r)
    cases Nat.blt (LibMod.md (Nat.succ (den R r)) j) (den R r) <;> rfl

end Found.Pnp3302

#print axioms Found.Pnp3302.drop_nil
#print axioms Found.Pnp3302.nth_nil
#print axioms Found.Pnp3302.nthD_eq
#print axioms Found.Pnp3302.den_kAtT
