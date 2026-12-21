/-
  T330 piece 2170. found/Pnp2170 -- the instruction list of the last-toucher branch (route (a)-2, concrete
  checker H10 step (v), part (E6) F6d). brL r e is the length of one branch list BrL (Pnp2169). LckSelL
  is the outer table dispatch over K rows (USelL, Pnp2167) followed, row after row, by the inner two-way
  table of row i and the two branch lists of (i, 0) and (i, 1). trS i is where row i starts and teS i e
  where branch (i, e) starts, both from the lengths. lcksel_of_code: a program holding LckSelL at o has
  the last-toucher branch layout LckSelAt (Pnp2130) at o with targets trS and teS.

  copyL_len, incs_len, brL, br_len, trS, teS, seg, SegS, segS_len, seg_at, LckSelL, lcksel_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2169
import lib.SemiC

namespace Found.Pnp2170

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1929 (code_app code_cons code_eq)
open Found.Pnp2167 (USelL USelS uselS_len usel_of_code)
open Found.Pnp2169 (BrL br_of_code IncsL LoadL)

theorem copyL_len (o a b t e : Nat) : (Found.Pnp1921.copyL o a b t e).length = 12 := rfl

theorem incs_len (H t : Nat) : forall o c, (IncsL H t o c).length = 7 * c
  | _, 0 => rfl
  | o, c + 1 => by
    show (Found.Pnp1922.IIncAtL o H t ++ IncsL H t (o + 7) c).length = 7 * (c + 1)
    rw [Found.Pnp668.len_app, incs_len H t (o + 7) c]
    show 7 + 7 * c = 7 * c + 7
    rw [Nat.add_comm]

def brL (psK Wps : Nat -> List Bool) (r e : Nat) : Nat :=
  56 + ((Wps (2 * r + e)).length + 85 + (12 + (7 + ((psK r).length + 64 + 7 * e)))) + (1 + (3 * (psK r).length + 450))

theorem br_len (o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e Acc Rej : Nat) (psK Wps : Nat -> List Bool) :
    (BrL o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e Acc Rej psK Wps).length = brL psK Wps r e := by
  unfold BrL LoadL
  rw [Found.Pnp668.len_app, Found.Pnp2164.DecBAtL_len, Found.Pnp668.len_app, Found.Pnp2164.DecBAtL_len, Found.Pnp668.len_app,
    Found.Pnp668.len_app, Found.Pnp2168.CofAtL_len, Found.Pnp668.len_app, copyL_len, Found.Pnp668.len_app, Found.Pnp2164.len_IIncAt,
    Found.Pnp668.len_app, Found.Pnp2168.HiRAtL_len, incs_len]
  rw [Found.Pnp2168.len_cons, Found.Pnp2169.LckL_len]
  unfold brL
  lib_natc

def trS (o K : Nat) (psK Wps : Nat -> List Bool) : Nat -> Nat
  | 0 => o + 16 * K + 1
  | i + 1 => trS o K psK Wps i + 33 + brL psK Wps i 0 + brL psK Wps i 1

def teS (o K : Nat) (psK Wps : Nat -> List Bool) : Nat -> Nat -> Nat
  | i, 0 => trS o K psK Wps i + 33
  | i, _ + 1 => trS o K psK Wps i + 33 + brL psK Wps i 0

def seg (o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej : Nat) (psK Wps : Nat -> List Bool) (i : Nat) : List IIns :=
  USelL (trS o K psK Wps i) k2 pp (G + 2) 2 (teS o K psK Wps i) Acc ++
    (BrL (teS o K psK Wps i 0) k k2 pp Sw Ss G J P U Nr Jk H T Wr i 0 Acc Rej psK Wps ++
     BrL (teS o K psK Wps i 1) k k2 pp Sw Ss G J P U Nr Jk H T Wr i 1 Acc Rej psK Wps)

def SegS (o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej : Nat) (psK Wps : Nat -> List Bool) : Nat -> List IIns
  | 0 => []
  | n + 1 => SegS o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n ++ seg o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n

theorem usel2_len (o k2 p t : Nat) (T : Nat -> Nat) (P : Nat) : (USelL o k2 p t 2 T P).length = 33 := by
  unfold USelL
  rw [Found.Pnp668.len_app, uselS_len]
  rfl

theorem segS_len (o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej : Nat) (psK Wps : Nat -> List Bool) : forall n,
    trS o K psK Wps 0 + (SegS o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n).length = trS o K psK Wps n
  | 0 => rfl
  | n + 1 => by
    show trS o K psK Wps 0 + (SegS o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n ++
      seg o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n).length = trS o K psK Wps n + 33 + brL psK Wps n 0 + brL psK Wps n 1
    unfold seg
    rw [Found.Pnp668.len_app, <- Nat.add_assoc, segS_len o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n,
      Found.Pnp668.len_app, Found.Pnp668.len_app, usel2_len, br_len, br_len, <- Nat.add_assoc, <- Nat.add_assoc]

theorem seg_at (q : List IIns) (o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej : Nat) (psK Wps : Nat -> List Bool) : forall n,
    CodeAt q (trS o K psK Wps 0) (SegS o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n) ->
    forall i, i < n -> CodeAt q (trS o K psK Wps i) (seg o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    obtain ⟨c1, c2⟩ := code_app q _ _ _ h
    rw [segS_len] at c2
    cases Found.Pnp2092.lt_or_ge' i n with
    | inl l => exact seg_at q o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps n c1 i l
    | inr g =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
      rw [e]
      exact c2

def LckSelL (o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej : Nat) (psK Wps : Nat -> List Bool) : List IIns :=
  USelL o k2 pp (G + 2) K (trS o K psK Wps) Acc ++ SegS o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps K

theorem lcksel_of_code (q : List IIns) (o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej : Nat) (psK Wps : Nat -> List Bool)
    (h : CodeAt q o (LckSelL o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps)) :
    Found.Pnp2130.LckSelAt q o k k2 pp Sw Ss G J P U Nr Jk H T Wr K Acc Rej psK Wps (trS o K psK Wps) (teS o K psK Wps) := by
  obtain ⟨c1, c2⟩ := code_app q _ _ _ h
  have e0 : o + (USelL o k2 pp (G + 2) K (trS o K psK Wps) Acc).length = trS o K psK Wps 0 := by
    unfold USelL
    rw [Found.Pnp668.len_app, uselS_len]
    rfl
  rw [e0] at c2
  have sg := seg_at q o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps K c2
  refine ⟨usel_of_code q o k2 pp (G + 2) K _ Acc c1, fun i hi => ?_, fun i e hi he => ?_⟩
  · exact usel_of_code q _ k2 pp (G + 2) 2 _ Acc (code_app q _ _ _ (sg i hi)).1
  · obtain ⟨_, r1⟩ := code_app q _ _ _ (sg i hi)
    rw [usel2_len] at r1
    obtain ⟨b0, b1⟩ := code_app q _ _ _ r1
    cases e with
    | zero => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, br_of_code q _ k k2 pp Sw Ss G J P U Nr Jk H T Wr i 0 Acc Rej psK Wps b0⟩
    | succ e' =>
      cases e' with
      | zero =>
        rw [br_len] at b1
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, br_of_code q _ k k2 pp Sw Ss G J P U Nr Jk H T Wr i 1 Acc Rej psK Wps b1⟩
      | succ e2 => exact absurd he (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le e2))))

end Found.Pnp2170

#print axioms Found.Pnp2170.copyL_len
#print axioms Found.Pnp2170.incs_len
#print axioms Found.Pnp2170.brL
#print axioms Found.Pnp2170.br_len
#print axioms Found.Pnp2170.trS
#print axioms Found.Pnp2170.teS
#print axioms Found.Pnp2170.seg
#print axioms Found.Pnp2170.SegS
#print axioms Found.Pnp2170.usel2_len
#print axioms Found.Pnp2170.segS_len
#print axioms Found.Pnp2170.seg_at
#print axioms Found.Pnp2170.LckSelL
#print axioms Found.Pnp2170.lcksel_of_code
