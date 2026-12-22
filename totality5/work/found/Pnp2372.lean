/-
  T330 piece 2372. found/Pnp2372 -- the standard nondeterministic time classes and the hierarchy target (cell 3,
  step (S0')).

  In NT k (Pnp2337) the decider's time is measured in the length of enc x w, and the certificate may be as long as
  a |x|^k + c, so the time in |x| can grow like |x|^(k k): that form does not give the Cook-form gap. InNPs T b L
  is the standard form: the decider of the verifier runs within T(|x|) steps on every enc x w with |w| <= b(|x|).
  NTs k: time and certificate bound a n^k + c. CookHierS k d: some language is in NTs (k + d) and not in NTs k; a
  fixed gap d suffices for the speed-up argument since (k + d) / k tends to 1. nrm reads any bit string as a record
  (the code rcode of Pnp2338; a final lone 1 is dropped), and nrm (rcode t) = t.
    * InNPs, NTs, CookHierS, nts_mono, nrm, nrm_rcode, nrm_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2371
import found.Pnp2337

namespace Found.Pnp2372

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (Runs)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Pnp2337 (pw)
open Found.Pnp2338 (ent rcode)

/-- Standard form: the decider of the verifier runs within T(|x|) steps on every enc x w with |w| <= b(|x|). -/
def InNPs (T b : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun D : List Ins =>
    (forall x w, w.length <= b x.length -> Exists fun N => Exists fun y => N <= T x.length /\
      Runs D N 0 (inpR (Found.Pnp4.enc x w)) D.length y /\ Inside D N (Cfg.mk 0 (inpR (Found.Pnp4.enc x w))) /\
      Found.Owf4.outBit (y 16) = V (Found.Pnp4.enc x w)) /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= b x.length /\ V (Found.Pnp4.enc x w) = true

def NTs (k : Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun a : Nat => Exists fun c : Nat => InNPs (pw a c k) (pw a c k) L

/-- The Cook-form hierarchy with exponent gap d. -/
def CookHierS (k d : Nat) : Prop :=
  Exists fun L : List Bool -> Bool => NTs (k + d) L /\ Not (NTs k L)

theorem nts_mono (T T' b : Nat -> Nat) (hT : forall n, T n <= T' n) (L : List Bool -> Bool) (h : InNPs T b L) :
    InNPs T' b L :=
  match h with
  | Exists.intro V (Exists.intro D (And.intro hD hL)) =>
    Exists.intro V (Exists.intro D (And.intro (fun x w hw => match hD x w hw with
      | Exists.intro N (Exists.intro y hy) => Exists.intro N (Exists.intro y
          (And.intro (Nat.le_trans hy.1 (hT _)) hy.2))) hL))

/-- Any bit string read as a record. -/
def nrm : List Bool -> List (Option Bool)
  | [] => []
  | false :: l => none :: nrm l
  | [true] => []
  | true :: b :: l => some b :: nrm l

theorem nrm_rcode : forall t : List (Option Bool), nrm (rcode t) = t
  | [] => rfl
  | none :: t => congrArg (List.cons none) (nrm_rcode t)
  | some b :: t => congrArg (List.cons (some b)) (nrm_rcode t)

theorem nrm_len : forall l : List Bool, (nrm l).length <= l.length
  | [] => Nat.le_refl 0
  | false :: l => Nat.succ_le_succ (nrm_len l)
  | [true] => Nat.zero_le 1
  | true :: _ :: l => Nat.le_succ_of_le (Nat.succ_le_succ (nrm_len l))

end Found.Pnp2372
#print axioms Found.Pnp2372.InNPs
#print axioms Found.Pnp2372.NTs
#print axioms Found.Pnp2372.CookHierS
#print axioms Found.Pnp2372.nts_mono
#print axioms Found.Pnp2372.nrm
#print axioms Found.Pnp2372.nrm_rcode
#print axioms Found.Pnp2372.nrm_len
