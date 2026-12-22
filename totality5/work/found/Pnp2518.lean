/-
  T330 piece 2518. found/Pnp2518 -- W37 tool (cc), step 19: AND is no function of few MOD_6 gates with ARBITRARY
  accepting sets.
  Walls: the bounds of Pnp2494-2516 use the restricted gate [c != 0 mod 6]; the literature model (generalized
  MOD_6^S gates, one accepting set S of Z_6 per gate) is wall W53. This piece removes the restriction for the bottom
  gates: a gate (g, A) outputs A (c mod 2) (c mod 3) for an arbitrary A : Bool -> S3 -> Bool (gvA).
  Over F_4 every function h of the residue s mod 3 is c0 + c1 w^s + c2 w^(2s) (dft, the Fourier transform on Z_3:
  3 = 1 in characteristic 2), and w^s for s = m3 c is one product term (Pnp2493.pw_lin), so h (m3 c) is a sum of 3
  terms (q3, sum_q3); the dependence on the parity is Shannon's rule A p s = A 0 s + p (A 0 s + A 1 s) with p a sum
  of 3|L| + 1 terms (Pnp2496.pT). So every generalized gate is a sum of 9|L| + 6 terms (len_gTA), and for any top
  function F: if x |-> F (gates x) is AND_n then 3^n <= 2^n prod_g (13 + 18 |L_g|) (junta6A).
  In gate counts this is t >= n log(3/2) / log(13 + 18n): a gate lower bound of order n / log n for depth-2
  MOD_6 o MOD_6 with arbitrary accepting sets at both levels (the top F is any Boolean function). Literature
  (original checked: CGPT FOCS 2006, Pago arXiv 2604.04760v2): only slightly superlinear WIRE bounds are known for
  this class; whether the gate bound here is already known is unverified.
    * BGA, gvA, gvsA, c0, c1, c2, dft, mulA, q3, all_q3, len_q3, sum_q3, gTA, all_gTA, len_gTA, sum_gTA, shA, prdA,
      all_shA, sum_shA, len_shA, junta6A.
  CIC dependence: none.
-/
import found.Pnp2501
import lib.Semi
namespace Found.Pnp2518
set_option autoImplicit false
open Found.Pnp2492 (F4 add mul S3 pw prodU Tm val sumT AllLen and_sparse)
open Found.Pnp2493 (addS dS lin emb emb_xor pw_lin dS_lin andB emb_and)
open Found.Pnp2495 (zs len_zs lin_split)
open Found.Pnp2496 (BG Lit par m3 cnt cntL qa qb pT all_pT sum_pT len_cat catT mulL sum_mulL all_mulL len_mulL
  len_app' sum_app all_app prod_zs mul_o add_z m3_add m3_lin len_qa)
open Found.Pnp2501 (shannon)

/-- A generalized MOD_6 gate: the literals and shift of Pnp2496 and an accepting rule A (c mod 2) (c mod 3). -/
abbrev BGA := Prod BG (Bool -> S3 -> Bool)

def gvA (g : BGA) (x : List Bool) : Bool := g.2 (par (cnt g.1 x)) (m3 (cnt g.1 x))

def gvsA (G : List BGA) (x : List Bool) : List Bool := G.map (fun g => gvA g x)

def c0 (h : S3 -> Bool) : F4 := add (emb (h .s0)) (add (emb (h .s1)) (emb (h .s2)))
def c1 (h : S3 -> Bool) : F4 := add (emb (h .s0)) (add (mul (emb (h .s1)) (pw .s2)) (mul (emb (h .s2)) (pw .s1)))
def c2 (h : S3 -> Bool) : F4 := add (emb (h .s0)) (add (mul (emb (h .s1)) (pw .s1)) (mul (emb (h .s2)) (pw .s2)))

/-- Fourier transform on Z_3 over F_4. -/
theorem dft (h : S3 -> Bool) (s : S3) : emb (h s) = add (c0 h) (add (mul (c1 h) (pw s)) (mul (c2 h) (pw (dS s)))) := by
  unfold c0 c1 c2
  generalize e0 : h .s0 = a
  generalize e1 : h .s1 = b
  generalize e2 : h .s2 = c
  cases s
  · rw [e0]; cases a <;> cases b <;> cases c <;> rfl
  · rw [e1]; cases a <;> cases b <;> cases c <;> rfl
  · rw [e2]; cases a <;> cases b <;> cases c <;> rfl

theorem mulA (a b c : F4) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The three terms of h (m3 c) for the gate g. -/
def q3 (n : Nat) (g : BG) (h : S3 -> Bool) : List Tm :=
  [(c0 h, zs n), (mul (c1 h) (pw (addS (m3 g.2) (qb g.1))), qa n g.1),
   (mul (c2 h) (pw (dS (addS (m3 g.2) (qb g.1)))), (qa n g.1).map dS)]

theorem all_q3 (n : Nat) (g : BG) (h : S3 -> Bool) : AllLen n (q3 n g h) :=
  ⟨len_zs n, len_qa n g.1, (Found.Pnp2493.len_map _).trans (len_qa n g.1), True.intro⟩

theorem len_q3 (n : Nat) (g : BG) (h : S3 -> Bool) : (q3 n g h).length = 3 := rfl

theorem sum_q3 (x : List Bool) (g : BG) (h : S3 -> Bool) :
    sumT (q3 x.length g h) x = emb (h (m3 (cnt g x))) := by
  have e : m3 (cnt g x) = lin (qa x.length g.1) (addS (m3 g.2) (qb g.1)) x := by
    show m3 (g.2 + cntL x g.1) = _
    rw [m3_add, m3_lin, lin_split (qa x.length g.1) (qb g.1) x,
      lin_split (qa x.length g.1) (addS (m3 g.2) (qb g.1)) x]
    generalize lin (qa x.length g.1) .s0 x = A; generalize m3 g.2 = B; generalize qb g.1 = C
    cases A <;> cases B <;> cases C <;> rfl
  rw [e, dft h, dS_lin, pw_lin, pw_lin]
  show add (mul (c0 h) (prodU (zs x.length) x))
    (add (mul (mul (c1 h) (pw (addS (m3 g.2) (qb g.1)))) (prodU (qa x.length g.1) x))
      (add (mul (mul (c2 h) (pw (dS (addS (m3 g.2) (qb g.1))))) (prodU ((qa x.length g.1).map dS) x)) .z)) = _
  rw [prod_zs, mul_o, add_z, mulA, mulA]

/-- The terms of a generalized gate: Shannon's rule in the parity. -/
def gTA (n : Nat) (g : BGA) : List Tm :=
  q3 n g.1 (g.2 false) ++ mulL (pT n g.1) (q3 n g.1 (fun s => xor (g.2 false s) (g.2 true s)))

theorem all_gTA (n : Nat) (g : BGA) : AllLen n (gTA n g) :=
  all_app n _ _ (all_q3 n g.1 _) (all_mulL n _ (all_q3 n g.1 _) _ (all_pT n g.1))

theorem len_gTA (n : Nat) (g : BGA) : (gTA n g).length = 9 * g.1.1.length + 6 := by
  show (q3 n g.1 (g.2 false) ++ mulL (pT n g.1) (q3 n g.1 (fun s => xor (g.2 false s) (g.2 true s)))).length = _
  rw [len_app', len_mulL]
  show 3 + ((catT n g.1.1).length + 1) * 3 = _
  rw [len_cat]
  generalize g.1.1.length = q
  lib_nat

theorem sum_gTA (x : List Bool) (g : BGA) : sumT (gTA x.length g) x = emb (gvA g x) := by
  show sumT (q3 x.length g.1 (g.2 false) ++
    mulL (pT x.length g.1) (q3 x.length g.1 (fun s => xor (g.2 false s) (g.2 true s)))) x =
    emb (g.2 (par (cnt g.1 x)) (m3 (cnt g.1 x)))
  rw [sum_app, sum_mulL x _ (all_q3 x.length g.1 _) _ (all_pT x.length g.1), sum_q3, sum_pT, sum_q3, emb_xor]
  generalize par (cnt g.1 x) = p
  generalize m3 (cnt g.1 x) = s
  cases p
  · generalize g.2 false s = a; generalize g.2 true s = b; cases a <;> cases b <;> rfl
  · generalize g.2 false s = a; generalize g.2 true s = b; cases a <;> cases b <;> rfl

/-- Shannon expansion of F over the generalized gates G. -/
def shA (n : Nat) : List BGA -> (List Bool -> Bool) -> List Tm
  | [], F => [(emb (F []), zs n)]
  | g :: G, F => shA n G (fun r => F (false :: r)) ++
      mulL (gTA n g) (shA n G (fun r => F (false :: r)) ++ shA n G (fun r => F (true :: r)))

def prdA : List BGA -> Nat
  | [] => 1
  | g :: G => (13 + 18 * g.1.1.length) * prdA G

theorem all_shA (n : Nat) : forall (G : List BGA) (F : List Bool -> Bool), AllLen n (shA n G F)
  | [], _ => ⟨len_zs n, True.intro⟩
  | g :: G, _ => all_app n _ _ (all_shA n G _)
      (all_mulL n _ (all_app n _ _ (all_shA n G _) (all_shA n G _)) _ (all_gTA n g))

theorem sum_shA (x : List Bool) : forall (G : List BGA) (F : List Bool -> Bool),
    sumT (shA x.length G F) x = emb (F (gvsA G x))
  | [], F => by
    show add (mul (emb (F [])) (prodU (zs x.length) x)) .z = emb (F [])
    rw [prod_zs, mul_o]; cases emb (F []) <;> rfl
  | g :: G, F => by
    show sumT (shA x.length G (fun r => F (false :: r)) ++
      mulL (gTA x.length g) (shA x.length G (fun r => F (false :: r)) ++ shA x.length G (fun r => F (true :: r)))) x =
      emb (F (gvA g x :: gvsA G x))
    rw [sum_app, sum_mulL x _ (all_app _ _ _ (all_shA _ G _) (all_shA _ G _)) _ (all_gTA _ g), sum_app, sum_gTA,
      sum_shA x G, sum_shA x G]
    have e : F (gvA g x :: gvsA G x) = cond (gvA g x) (F (true :: gvsA G x)) (F (false :: gvsA G x)) := by
      cases gvA g x <;> rfl
    rw [e, shannon]

theorem len_shA (n : Nat) : forall (G : List BGA) (F : List Bool -> Bool), (shA n G F).length <= prdA G
  | [], _ => Nat.le_refl 1
  | g :: G, F => by
    show (shA n G (fun r => F (false :: r)) ++
      mulL (gTA n g) (shA n G (fun r => F (false :: r)) ++ shA n G (fun r => F (true :: r)))).length <= _
    rw [len_app', len_mulL, len_app', len_gTA]
    have h0 := len_shA n G (fun r => F (false :: r))
    have h1 := len_shA n G (fun r => F (true :: r))
    generalize (shA n G (fun r => F (false :: r))).length = a at h0 ⊢
    generalize (shA n G (fun r => F (true :: r))).length = b at h1 ⊢
    show a + (9 * g.1.1.length + 6) * (a + b) <= (13 + 18 * g.1.1.length) * prdA G
    have s : a + b <= prdA G + prdA G := Nat.add_le_add h0 h1
    have t := Nat.add_le_add h0 (Nat.mul_le_mul_left (9 * g.1.1.length + 6) s)
    apply Nat.le_trans t
    have e : prdA G + (9 * g.1.1.length + 6) * (prdA G + prdA G) = (13 + 18 * g.1.1.length) * prdA G := by
      generalize prdA G = p; generalize g.1.1.length = q; lib_nat
    rw [e]; exact Nat.le_refl _

/-- **AND_n as any function F of MOD_6 gates G with arbitrary accepting sets forces
    3^n <= 2^n prod_g (13 + 18 |L_g|).** -/
theorem junta6A (n : Nat) (G : List BGA) (F : List Bool -> Bool)
    (h : forall x : List Bool, x.length = n -> F (gvsA G x) = andB x) : 3 ^ n <= 2 ^ n * prdA G := by
  apply Nat.le_trans (and_sparse n (shA n G F) (all_shA n G F) (fun x hx => by
    rw [← hx, sum_shA, h x hx, emb_and]))
  exact Nat.mul_le_mul_left _ (len_shA n G F)

end Found.Pnp2518

#print axioms Found.Pnp2518.dft
#print axioms Found.Pnp2518.mulA
#print axioms Found.Pnp2518.all_q3
#print axioms Found.Pnp2518.len_q3
#print axioms Found.Pnp2518.sum_q3
#print axioms Found.Pnp2518.all_gTA
#print axioms Found.Pnp2518.len_gTA
#print axioms Found.Pnp2518.sum_gTA
#print axioms Found.Pnp2518.all_shA
#print axioms Found.Pnp2518.sum_shA
#print axioms Found.Pnp2518.len_shA
#print axioms Found.Pnp2518.junta6A
