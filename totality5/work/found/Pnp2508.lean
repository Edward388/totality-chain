/-
  T330 piece 2508. found/Pnp2508 -- W37 tool (cc), step 13: depth 3, the mod-2 part of the top, over F_4.
  Walls avoided: W51 (a middle gate is any function of its own MOD_6 bottom gates, so it costs a product over its own
  fan-in only, Pnp2501; the top's mod-2 part is a XOR, which is addition in characteristic 2, so no product over the
  top fan-in appears), W47, W48.
  A middle gate m = (F, G) reads its bottom MOD_6 gates G and outputs F (G x). The top's mod-2 part is
  par k0 xor m_1 x xor ... xor m_t x; over F_4 it is the sum of the Shannon expansions of the middle gates plus one
  constant term (sum_midT). If it computes AND_n then 3^n <= 2^n (1 + sum_j prod_{g in G_j} (11 + 18|L_g|))
  (dep3_par).
    * Mid, mv, xorM, midT, prdM, sum_midT, all_midT, len_midT, dep3_par.
  CIC dependence: none.
-/
import found.Pnp2501
namespace Found.Pnp2508
set_option autoImplicit false
open Found.Pnp2492 (F4 add mul Tm val sumT AllLen and_sparse andF)
open Found.Pnp2493 (emb andB emb_and emb_xor)
open Found.Pnp2496 (BG par sum_app all_app len_app' mul_o prod_zs)
open Found.Pnp2495 (zs len_zs)
open Found.Pnp2501 (gvs shT prd sum_shT all_shT len_shT)

/-- A middle gate: a Boolean function of its own bottom MOD_6 gates. -/
abbrev Mid := Prod (List Bool -> Bool) (List BG)

def mv (m : Mid) (x : List Bool) : Bool := m.1 (gvs m.2 x)

def xorM : List Mid -> List Bool -> Bool
  | [], _ => false
  | m :: M, x => xor (mv m x) (xorM M x)

def midT (n : Nat) : List Mid -> List Tm
  | [] => []
  | m :: M => shT n m.2 m.1 ++ midT n M

def prdM : List Mid -> Nat
  | [] => 0
  | m :: M => prd m.2 + prdM M

theorem sum_midT (x : List Bool) : forall M : List Mid, sumT (midT x.length M) x = emb (xorM M x)
  | [] => rfl
  | m :: M => by
    show sumT (shT x.length m.2 m.1 ++ midT x.length M) x = emb (xor (m.1 (gvs m.2 x)) (xorM M x))
    rw [sum_app, sum_shT, sum_midT x M, emb_xor]

theorem all_midT (n : Nat) : forall M : List Mid, AllLen n (midT n M)
  | [] => True.intro
  | m :: M => all_app n _ _ (all_shT n m.2 m.1) (all_midT n M)

theorem len_midT (n : Nat) : forall M : List Mid, (midT n M).length <= prdM M
  | [] => Nat.le_refl 0
  | m :: M => by
    show (shT n m.2 m.1 ++ midT n M).length <= prd m.2 + prdM M
    rw [len_app']
    exact Nat.add_le_add (len_shT n m.2 m.1) (len_midT n M)

/-- **The mod-2 part of a depth-3 MOD_6 o ANY o MOD_6 formula computing AND_n.** -/
theorem dep3_par (n : Nat) (M : List Mid) (k0 : Nat)
    (h : forall x : List Bool, x.length = n -> xor (par k0) (xorM M x) = andB x) :
    3 ^ n <= 2 ^ n * (1 + prdM M) := by
  have hs := and_sparse n ((emb (par k0), zs n) :: midT n M) ⟨len_zs n, all_midT n M⟩ (fun x hx => by
    rw [← hx]
    show add (mul (emb (par k0)) (Found.Pnp2492.prodU (zs x.length) x)) (sumT (midT x.length M) x) = andF x
    rw [prod_zs, mul_o, sum_midT, ← emb_xor, h x hx, emb_and])
  apply Nat.le_trans hs
  apply Nat.mul_le_mul_left
  show (midT n M).length + 1 <= 1 + prdM M
  rw [Nat.add_comm _ 1]
  exact Nat.add_le_add_left (len_midT n M) 1

end Found.Pnp2508

#print axioms Found.Pnp2508.sum_midT
#print axioms Found.Pnp2508.all_midT
#print axioms Found.Pnp2508.len_midT
#print axioms Found.Pnp2508.dep3_par
