/-
  T330 piece 2511. found/Pnp2511 -- W37 tool (cc), step 15: depth-3 MOD_6 o ANY o MOD_6 formulas for AND.
  Walls avoided: W51 (closed for middle gates that are functions of their own bottom MOD_6 gates: the top's mod-2
  part is a sum over F_4, Pnp2508, and its mod-3 part a square of a sum over F_3, Pnp2510), W47.
  A depth-3 formula: middle gates m_j = F_j (G_j x) with G_j MOD_6 gates over literals and F_j any Boolean function,
  top MOD_6 gate with constant k0 over the m_j (top63). As in Pnp2498, AND is true only at 1^n, so one part of the top
  computes AND_n alone; the mod-2 part is Pnp2508.dep3_par, the mod-3 part is Pnp2510.dep3_m3 read through lst.
  dep3_mod6: 3^n <= 2^n (1 + sum_j prd G_j) or 2^n <= (1 + sum_j prd3 G_j)^2, where prd G = prod_g (11 + 18|L_g|) and
  prd3 G = prod_g (5 + 6(1 + 2|L_g|)^2). With middle fan-in at most t and bottom fan-in at most n, the formula needs
  about (3/2)^n / (11 + 18n)^t or 2^{n/2} / (5 + 6(2n+1)^2)^t middle gates.
    * cntM, top63, par_bit, par_cntM, gvF_lt, gvsF_lst, sumMF_lst, dep3_mod6.
  CIC dependence: none.
-/
import found.Pnp2508
import found.Pnp2510
import found.Pnp2498
namespace Found.Pnp2511
set_option autoImplicit false
open Found.Pnp2493 (nzB andB)
open Found.Pnp2496 (par m3 BG gv par_add)
open Found.Pnp2497 (gvF)
open Found.Pnp2501 (gvs prd)
open Found.Pnp2503 (gvsF prd3 VGs)
open Found.Pnp2508 (Mid mv xorM prdM dep3_par)
open Found.Pnp2510 (MidF mvF sumMF topM3 prdM3 VMs dep3_m3)
open Found.Pnp2498 (ones len_ones and_ones and_ones' and_lst len_lst gvF_asg cntF_lt)
open LibAccEwAF2 (asgB)

def cntM (x : List Bool) : List Mid -> Nat
  | [] => 0
  | m :: M => cond (mv m x) 1 0 + cntM x M

/-- The depth-3 formula: a top MOD_6 gate with constant k0 over the middle gates M. -/
def top63 (M : List Mid) (k0 : Nat) (x : List Bool) : Bool :=
  par (k0 + cntM x M) || nzB (m3 (k0 + cntM x M))

theorem par_bit (b : Bool) : par (cond b 1 0) = b := by cases b <;> rfl

theorem par_cntM (x : List Bool) : forall M : List Mid, par (cntM x M) = xorM M x
  | [] => rfl
  | m :: M => by
    show par (cond (mv m x) 1 0 + cntM x M) = xor (mv m x) (xorM M x)
    rw [par_add, par_bit, par_cntM x M]

theorem gvF_lt (n : Nat) (y z : Nat -> Bool) (h : forall i, i < n -> y i = z i) (g : BG)
    (hv : Found.Pnp2468.VL n g.1) : gvF g y = gvF g z := by
  show (par (g.2 + Found.Pnp2497.cntF y g.1) || nzB (m3 (g.2 + Found.Pnp2497.cntF y g.1))) =
    (par (g.2 + Found.Pnp2497.cntF z g.1) || nzB (m3 (g.2 + Found.Pnp2497.cntF z g.1)))
  rw [cntF_lt n y z h g.1 hv]

theorem gvsF_lst (n : Nat) (y : Nat -> Bool) : forall G : List BG, VGs n G ->
    gvsF G y = gvs G (Found.Pnp2480.lst y n)
  | [], _ => rfl
  | g :: G, hv => by
    show gvF g y :: gvsF G y = gv g (Found.Pnp2480.lst y n) :: gvs G (Found.Pnp2480.lst y n)
    rw [gvF_lt n y (asgB (Found.Pnp2480.lst y n)) (fun i hi => (Found.Pnp2480.asg_lst n y i hi).symm) g hv.1,
      gvF_asg, gvsF_lst n y G hv.2]

theorem sumMF_lst (n : Nat) (y : Nat -> Bool) : forall M : List Mid, VMs n M ->
    sumMF y M = cntM (Found.Pnp2480.lst y n) M
  | [], _ => rfl
  | m :: M, hv => by
    show cond (m.1 (gvsF m.2 y)) 1 0 + sumMF y M = cond (m.1 (gvs m.2 (Found.Pnp2480.lst y n))) 1 0 + cntM _ M
    rw [gvsF_lst n y m.2 hv.1, sumMF_lst n y M hv.2]

/-- **A depth-3 MOD_6 o ANY o MOD_6 formula computing AND_n.** -/
theorem dep3_mod6 (n : Nat) (M : List Mid) (k0 : Nat) (hv : VMs n M)
    (h : forall x : List Bool, x.length = n -> top63 M k0 x = andB x) :
    3 ^ n <= 2 ^ n * (1 + prdM M) \/ 2 ^ n <= (1 + prdM3 M) * (1 + prdM3 M) := by
  have ho : top63 M k0 (ones n) = true := by rw [h (ones n) (len_ones n), and_ones']
  have one_case : forall x : List Bool, x.length = n -> andB x = true -> x = ones n := by
    intro x hx ha; rw [and_ones x ha, hx]
  cases hp : par (k0 + cntM (ones n) M) with
  | true =>
    refine Or.inl (dep3_par n M k0 (fun x hx => ?_))
    rw [← par_cntM, ← par_add]
    cases ha : andB x with
    | true => rw [one_case x hx ha]; exact hp
    | false =>
      have t := h x hx
      rw [ha] at t
      cases e : par (k0 + cntM x M) with
      | false => rfl
      | true => rw [top63, e] at t; exact Bool.noConfusion t
  | false =>
    have hm : nzB (m3 (k0 + cntM (ones n) M)) = true := by
      have t := ho; rw [top63, hp] at t; exact t
    refine Or.inr (dep3_m3 n M k0 hv (fun y => ?_))
    show nzB (m3 (k0 + sumMF y M)) = _
    rw [sumMF_lst n y M hv, and_lst]
    have hx := len_lst n y
    generalize Found.Pnp2480.lst y n = x at hx ⊢
    cases ha : andB x with
    | true => rw [one_case x hx ha]; exact hm
    | false =>
      have t := h x hx
      rw [ha] at t
      cases e : nzB (m3 (k0 + cntM x M)) with
      | false => rfl
      | true =>
        rw [top63, e] at t
        have t' : true = false := by
          rw [← t]; cases par (k0 + cntM x M) <;> rfl
        exact Bool.noConfusion t'

end Found.Pnp2511

#print axioms Found.Pnp2511.par_bit
#print axioms Found.Pnp2511.par_cntM
#print axioms Found.Pnp2511.gvF_lt
#print axioms Found.Pnp2511.gvsF_lst
#print axioms Found.Pnp2511.sumMF_lst
#print axioms Found.Pnp2511.dep3_mod6
