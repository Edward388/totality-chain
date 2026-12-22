/-
  T330 piece 2498. found/Pnp2498 -- W37 tool (cc), step 7: depth-2 MOD_6 formulas for AND need exponential size.
  Walls avoided: W47 (IP is cheap for depth-2 MOD_6 by a top MOD_6 gate of fan-in m + 1; AND is not), W48, W49, W46.
  A depth-2 MOD_6 formula (G, k0) over literals reads the count N = k0 + #{bottom gates that are true} and outputs
  [N != 0 mod 6] = par N || [N != 0 mod 3] (top6). If it computes AND_n then at the all-ones input one of the two parts
  is true, and since AND is false everywhere else, that part computes AND_n by itself (split). The mod-2 part is the
  F_4 case of Pnp2496 (topP_eq), the mod-3 part is the F_3 case of Pnp2497 (read the input through lst and asgB,
  m3_bridge). So 3^n <= 2^n (1 + wt G) or 2^n <= (1 + wt3 G)^2, where wt and wt3 are polynomial in the number of
  gates and the fan-ins (dep2_mod6).
    * sumL, top6, ones, xorB_par, topP_eq, cntF_asg, gvF_asg, sumB_asg, cntF_lt, sumB_lt, and_lst, len_lst, and_ones,
      len_ones, and_ones', m3_bridge, dep2_mod6.
  CIC dependence: none.
-/
import found.Pnp2497
import found.Pnp2480
import lib.Semi
namespace Found.Pnp2498
set_option autoImplicit false
open Found.Pnp2493 (nzB andB)
open Found.Pnp2496 (par m3 Lit lv cntL BG cnt gv xorB topP wt par_add par_and)
open Found.Pnp2497 (lvF cntF gvF sumB topM VG3 wt3 m3_and)
open Found.Pnp2468 (VL shx)
open LibAccEwAF2 (asgB)

def sumL (x : List Bool) : List BG -> Nat
  | [] => 0
  | g :: G => cond (gv g x) (sumL x G + 1) (sumL x G)

/-- The depth-2 MOD_6 formula: a top MOD_6 gate with constant k0 over the bottom gates G. -/
def top6 (G : List BG) (k0 : Nat) (x : List Bool) : Bool :=
  par (k0 + sumL x G) || nzB (m3 (k0 + sumL x G))

def ones : Nat -> List Bool
  | 0 => []
  | n + 1 => true :: ones n

theorem xorB_par (x : List Bool) : forall G : List BG, xorB G x = par (sumL x G)
  | [] => rfl
  | g :: G => by
    show xor (gv g x) (xorB G x) = par (cond (gv g x) (sumL x G + 1) (sumL x G))
    rw [xorB_par x G]
    cases gv g x with
    | true => show xor true (par (sumL x G)) = !(par (sumL x G)); cases par (sumL x G) <;> rfl
    | false => show xor false (par (sumL x G)) = par (sumL x G); cases par (sumL x G) <;> rfl

theorem topP_eq (G : List BG) (k0 : Nat) (x : List Bool) : topP G k0 x = par (k0 + sumL x G) := by
  show xor (par k0) (xorB G x) = _
  rw [xorB_par, par_add]

theorem cntF_asg (x : List Bool) : forall L : List Lit, cntF (asgB x) L = cntL x L
  | [] => rfl
  | l :: L => by
    show cond (lvF (asgB x) l) (cntF (asgB x) L + 1) (cntF (asgB x) L) = cond (lv x l) (cntL x L + 1) (cntL x L)
    rw [cntF_asg x L]; rfl

theorem gvF_asg (x : List Bool) (g : BG) : gvF g (asgB x) = gv g x := by
  show (par (g.2 + cntF (asgB x) g.1) || nzB (m3 (g.2 + cntF (asgB x) g.1))) = (par (g.2 + cntL x g.1) || nzB (m3 (g.2 + cntL x g.1)))
  rw [cntF_asg]

theorem sumB_asg (x : List Bool) : forall G : List BG, sumB (asgB x) G = sumL x G
  | [] => rfl
  | g :: G => by
    show cond (gvF g (asgB x)) (sumB (asgB x) G + 1) (sumB (asgB x) G) = cond (gv g x) (sumL x G + 1) (sumL x G)
    rw [gvF_asg, sumB_asg x G]

theorem cntF_lt (n : Nat) (y z : Nat -> Bool) (h : forall i, i < n -> y i = z i) :
    forall L : List Lit, VL n L -> cntF y L = cntF z L
  | [], _ => rfl
  | l :: L, hv => by
    show cond (cond l.1 (y l.2) (!(y l.2))) (cntF y L + 1) (cntF y L) = cond (cond l.1 (z l.2) (!(z l.2))) (cntF z L + 1) (cntF z L)
    rw [h l.2 hv.1, cntF_lt n y z h L hv.2]

theorem sumB_lt (n : Nat) (y z : Nat -> Bool) (h : forall i, i < n -> y i = z i) :
    forall G : List BG, VG3 n G -> sumB y G = sumB z G
  | [], _ => rfl
  | g :: G, hv => by
    show cond (par (g.2 + cntF y g.1) || nzB (m3 (g.2 + cntF y g.1))) (sumB y G + 1) (sumB y G) =
      cond (par (g.2 + cntF z g.1) || nzB (m3 (g.2 + cntF z g.1))) (sumB z G + 1) (sumB z G)
    rw [cntF_lt n y z h g.1 hv.1, sumB_lt n y z h G hv.2]

theorem and_lst : forall (n : Nat) (y : Nat -> Bool), Found.Pnp2468.andB n y = andB (Found.Pnp2480.lst y n)
  | 0, _ => rfl
  | n + 1, y => by
    show (y 0 && Found.Pnp2468.andB n (shx y)) = (y 0 && andB (Found.Pnp2480.lst (shx y) n))
    rw [and_lst n (shx y)]

theorem len_lst : forall (n : Nat) (y : Nat -> Bool), (Found.Pnp2480.lst y n).length = n
  | 0, _ => rfl
  | n + 1, y => congrArg Nat.succ (len_lst n (shx y))

theorem and_ones : forall x : List Bool, andB x = true -> x = ones x.length
  | [], _ => rfl
  | c :: x, h => by
    cases c with
    | false => exact Bool.noConfusion h
    | true =>
      show true :: x = true :: ones x.length
      rw [← and_ones x h]

theorem len_ones : forall n : Nat, (ones n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_ones n)

theorem and_ones' : forall n : Nat, andB (ones n) = true
  | 0 => rfl
  | n + 1 => and_ones' n

/-- The F_3 form of the mod-3 part reads the same values as the list form. -/
theorem m3_bridge (n : Nat) (G : List BG) (k0 : Nat) (hv : VG3 n G) (y : Nat -> Bool) :
    topM G k0 y = nzB (m3 (k0 + sumL (Found.Pnp2480.lst y n) G)) := by
  show nzB (m3 (k0 + sumB y G)) = _
  rw [sumB_lt n y (asgB (Found.Pnp2480.lst y n)) (fun i hi => (Found.Pnp2480.asg_lst n y i hi).symm) G hv, sumB_asg]

/-- **A depth-2 MOD_6 formula computing AND_n has 3^n <= 2^n (1 + wt G) or 2^n <= (1 + wt3 G)^2.** -/
theorem dep2_mod6 (n : Nat) (G : List BG) (k0 : Nat) (hv : VG3 n G)
    (h : forall x : List Bool, x.length = n -> top6 G k0 x = andB x) :
    3 ^ n <= 2 ^ n * (1 + wt G) \/ 2 ^ n <= (1 + wt3 G) * (1 + wt3 G) := by
  have ho : top6 G k0 (ones n) = true := by rw [h (ones n) (len_ones n), and_ones']
  have one_case : forall x : List Bool, x.length = n -> andB x = true -> x = ones n := by
    intro x hx ha; rw [and_ones x ha, hx]
  cases hp : par (k0 + sumL (ones n) G) with
  | true =>
    refine Or.inl (par_and n G k0 (fun x hx => ?_))
    rw [topP_eq]
    cases ha : andB x with
    | true => rw [one_case x hx ha]; exact hp
    | false =>
      have t := h x hx
      rw [ha] at t
      show par (k0 + sumL x G) = false
      cases e : par (k0 + sumL x G) with
      | false => rfl
      | true => rw [top6, e] at t; exact Bool.noConfusion t
  | false =>
    have hm : nzB (m3 (k0 + sumL (ones n) G)) = true := by
      have t := ho; rw [top6, hp] at t; exact t
    refine Or.inr (m3_and n G k0 hv (fun y => ?_))
    rw [m3_bridge n G k0 hv y, and_lst]
    have hx := len_lst n y
    generalize Found.Pnp2480.lst y n = x at hx ⊢
    cases ha : andB x with
    | true => rw [one_case x hx ha]; exact hm
    | false =>
      have t := h x hx
      rw [ha] at t
      cases e : nzB (m3 (k0 + sumL x G)) with
      | false => rfl
      | true =>
        rw [top6, e] at t
        have t' : true = false := by
          rw [← t]; cases par (k0 + sumL x G) <;> rfl
        exact Bool.noConfusion t'

end Found.Pnp2498

#print axioms Found.Pnp2498.xorB_par
#print axioms Found.Pnp2498.topP_eq
#print axioms Found.Pnp2498.cntF_asg
#print axioms Found.Pnp2498.gvF_asg
#print axioms Found.Pnp2498.sumB_asg
#print axioms Found.Pnp2498.cntF_lt
#print axioms Found.Pnp2498.sumB_lt
#print axioms Found.Pnp2498.and_lst
#print axioms Found.Pnp2498.len_lst
#print axioms Found.Pnp2498.and_ones
#print axioms Found.Pnp2498.len_ones
#print axioms Found.Pnp2498.and_ones'
#print axioms Found.Pnp2498.m3_bridge
#print axioms Found.Pnp2498.dep2_mod6
