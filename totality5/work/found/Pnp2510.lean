/-
  T330 piece 2510. found/Pnp2510 -- W37 tool (cc), step 14: depth 3, the mod-3 part of the top, over F_3.
  Walls avoided: W51 (a middle gate is any function of its own MOD_6 bottom gates and costs a product over its own
  fan-in only, Pnp2503; the top's mod-3 part is [N != 0 mod 3] = N^2 with N = k0 + sum_j m_j x, a square of a sum,
  so it costs (1 + sum_j cost_j)^2, not a product over the top fan-in), W38/B6 (exact over F_3).
  With middle gates read from x : Nat -> Bool, the F_3 value of the count N is the sum of the Shannon expansions plus
  a constant (sum_topL3); the mod-3 part is its square (emb_top3). If it computes AND_n then
  2^n <= (1 + sum_j prod_{g in G_j} (5 + 6 (1 + 2|L_g|)^2))^2 (dep3_m3).
    * MidF, mvF, sumMF, topM3, mlist, topL3, prdM3, VMs, cz_bit, sum_mlist, sum_topL3, len_mlist, dep3_m3.
  CIC dependence: none.
-/
import found.Pnp2506
namespace Found.Pnp2510
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod)
open Found.Pnp2468 (tab tab_congr emb emb_and tab_and andB)
open Found.Pnp2469 (E sumF sumF_app sumF_prod tab_sumF chiE)
open Found.Pnp2493 (nzB)
open Found.Pnp2496 (m3)
open Found.Pnp2497 (BGF cz cz_add emb_nz3 z_one len_app')
open Found.Pnp2503 (gvsF shF prd3 VGs sum_shF len_shF)

abbrev MidF := Prod (List Bool -> Bool) (List BGF)

def mvF (m : MidF) (x : Nat -> Bool) : Bool := m.1 (gvsF m.2 x)

def sumMF (x : Nat -> Bool) : List MidF -> Nat
  | [] => 0
  | m :: M => cond (mvF m x) 1 0 + sumMF x M

/-- The mod-3 part of the top MOD_6 gate over the middle gates M. -/
def topM3 (M : List MidF) (k0 : Nat) (x : Nat -> Bool) : Bool := nzB (m3 (k0 + sumMF x M))

def mlist : List MidF -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | m :: M => shF m.2 m.1 ++ mlist M

def topL3 (M : List MidF) (k0 : Nat) : List (Prod Z3 (Nat -> Bool)) := (cz k0, E) :: mlist M

def prdM3 : List MidF -> Nat
  | [] => 0
  | m :: M => prd3 m.2 + prdM3 M

def VMs (n : Nat) : List MidF -> Prop
  | [] => True
  | m :: M => VGs n m.2 /\ VMs n M

theorem cz_bit (b : Bool) : cz (cond b 1 0) = emb b := by cases b <;> rfl

theorem sum_mlist (n : Nat) (x : Nat -> Bool) : forall M : List MidF, VMs n M -> sumF n (mlist M) x = cz (sumMF x M)
  | [], _ => rfl
  | m :: M, hv => by
    show sumF n (shF m.2 m.1 ++ mlist M) x = cz (cond (m.1 (gvsF m.2 x)) 1 0 + sumMF x M)
    rw [sumF_app, sum_shF n x m.2 m.1 hv.1, sum_mlist n x M hv.2, cz_add, cz_bit]

theorem sum_topL3 (n : Nat) (x : Nat -> Bool) (M : List MidF) (k0 : Nat) (hv : VMs n M) :
    sumF n (topL3 M k0) x = cz (k0 + sumMF x M) := by
  show zadd (zmul (cz k0) (Found.Pnp2468.chiF n E x)) (sumF n (mlist M) x) = _
  rw [chiE, z_one, sum_mlist n x M hv, cz_add]

theorem len_mlist : forall M : List MidF, (mlist M).length <= prdM3 M
  | [] => Nat.le_refl 0
  | m :: M => by
    show (shF m.2 m.1 ++ mlist M).length <= prd3 m.2 + prdM3 M
    rw [len_app']
    exact Nat.add_le_add (len_shF m.2 m.1) (len_mlist M)

/-- **The mod-3 part of a depth-3 MOD_6 o ANY o MOD_6 formula computing AND_n.** -/
theorem dep3_m3 (n : Nat) (M : List MidF) (k0 : Nat) (hv : VMs n M)
    (h : forall x : Nat -> Bool, topM3 M k0 x = andB n x) :
    2 ^ n <= (1 + prdM3 M) * (1 + prdM3 M) := by
  have e1 : tab n (sumF n (prodL (topL3 M k0) (topL3 M k0))) = andT n := by
    rw [tab_congr n _ (Found.Pnp2468.andF n) (fun x => by
      rw [sumF_prod, sum_topL3 n x M k0 hv, ← emb_nz3]
      show emb (topM3 M k0 x) = _
      rw [h x, emb_and]), tab_and]
  rw [tab_sumF] at e1
  have hr := and_rank n _ e1
  rw [len_prod] at hr
  have hl : (topL3 M k0).length <= 1 + prdM3 M := by
    show (mlist M).length + 1 <= 1 + prdM3 M
    rw [Nat.add_comm _ 1]
    exact Nat.add_le_add_left (len_mlist M) 1
  exact Nat.le_trans hr (Nat.mul_le_mul hl hl)

end Found.Pnp2510

#print axioms Found.Pnp2510.cz_bit
#print axioms Found.Pnp2510.sum_mlist
#print axioms Found.Pnp2510.sum_topL3
#print axioms Found.Pnp2510.len_mlist
#print axioms Found.Pnp2510.dep3_m3
