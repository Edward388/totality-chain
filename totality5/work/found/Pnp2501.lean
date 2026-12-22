/-
  T330 piece 2501. found/Pnp2501 -- W37 tool (cc), step 10: AND is no function of few MOD_6 gates.
  Walls avoided: W51 (no product over a middle fan-in is needed: the top is an arbitrary Boolean function of t bottom
  gates, expanded by Shannon's rule), W47, W48, W49.
  For an arbitrary F : List Bool -> Bool and bottom MOD_6 gates G over literals (Pnp2496), the function
  x |-> F (G x) over F_4 is shT F G: emb F (b :: r) = emb F0 r + emb b (emb F0 r + emb F1 r) (shannon), so it is a sum of
  at most prod_g (1 + 2 (9|L_g| + 5)) terms (len_shT). If it computes AND_n then 3^n <= 2^n prod_g (11 + 18|L_g|)
  (junta6): AND_n is no function of t MOD_6 gates of fan-in at most n unless (11 + 18n)^t >= (3/2)^n.
    * gvs, shT, prd, shannon, sum_shT, all_shT, len_shT, junta6.
  CIC dependence: none.
-/
import found.Pnp2496
import lib.Semi
namespace Found.Pnp2501
set_option autoImplicit false
open Found.Pnp2492 (F4 add mul Tm val sumT AllLen and_sparse andF)
open Found.Pnp2493 (emb andB emb_and)
open Found.Pnp2496 (BG gv gT mulL sum_gT all_gT len_gT sum_app sum_mulL all_app all_mulL len_app' len_mulL mul_o prod_zs)
open Found.Pnp2495 (zs len_zs)

def gvs (G : List BG) (x : List Bool) : List Bool := G.map (fun g => gv g x)

/-- Shannon expansion of F over the gates G, as F_4 terms. -/
def shT (n : Nat) : List BG -> (List Bool -> Bool) -> List Tm
  | [], F => [(emb (F []), zs n)]
  | g :: G, F => shT n G (fun r => F (false :: r)) ++
      mulL (gT n g) (shT n G (fun r => F (false :: r)) ++ shT n G (fun r => F (true :: r)))

def prd : List BG -> Nat
  | [] => 1
  | g :: G => (11 + 18 * g.1.length) * prd G

theorem shannon (b a c : Bool) : emb (cond b c a) = add (emb a) (mul (emb b) (add (emb a) (emb c))) := by
  cases b <;> cases a <;> cases c <;> rfl

theorem all_shT (n : Nat) : forall (G : List BG) (F : List Bool -> Bool), AllLen n (shT n G F)
  | [], _ => ⟨len_zs n, True.intro⟩
  | g :: G, _ => all_app n _ _ (all_shT n G _) (all_mulL n _ (all_app n _ _ (all_shT n G _) (all_shT n G _)) _ (all_gT n g))

theorem sum_shT (x : List Bool) : forall (G : List BG) (F : List Bool -> Bool),
    sumT (shT x.length G F) x = emb (F (gvs G x))
  | [], F => by
    show add (mul (emb (F [])) (Found.Pnp2492.prodU (zs x.length) x)) .z = emb (F [])
    rw [prod_zs, mul_o]; cases emb (F []) <;> rfl
  | g :: G, F => by
    show sumT (shT x.length G (fun r => F (false :: r)) ++
      mulL (gT x.length g) (shT x.length G (fun r => F (false :: r)) ++ shT x.length G (fun r => F (true :: r)))) x =
      emb (F (gv g x :: gvs G x))
    rw [sum_app, sum_mulL x _ (all_app _ _ _ (all_shT _ G _) (all_shT _ G _)) _ (all_gT _ g), sum_app, sum_gT,
      sum_shT x G, sum_shT x G]
    have e : F (gv g x :: gvs G x) = cond (gv g x) (F (true :: gvs G x)) (F (false :: gvs G x)) := by
      cases gv g x <;> rfl
    rw [e, shannon]

theorem len_shT (n : Nat) : forall (G : List BG) (F : List Bool -> Bool), (shT n G F).length <= prd G
  | [], _ => Nat.le_refl 1
  | g :: G, F => by
    show (shT n G (fun r => F (false :: r)) ++
      mulL (gT n g) (shT n G (fun r => F (false :: r)) ++ shT n G (fun r => F (true :: r)))).length <= _
    rw [len_app', len_mulL, len_app', len_gT]
    have h0 := len_shT n G (fun r => F (false :: r))
    have h1 := len_shT n G (fun r => F (true :: r))
    generalize (shT n G (fun r => F (false :: r))).length = a at h0 ⊢
    generalize (shT n G (fun r => F (true :: r))).length = b at h1 ⊢
    show a + (9 * g.1.length + 5) * (a + b) <= (11 + 18 * g.1.length) * prd G
    have s : a + b <= prd G + prd G := Nat.add_le_add h0 h1
    have t := Nat.add_le_add h0 (Nat.mul_le_mul_left (9 * g.1.length + 5) s)
    apply Nat.le_trans t
    have e : prd G + (9 * g.1.length + 5) * (prd G + prd G) = (11 + 18 * g.1.length) * prd G := by
      generalize prd G = p; generalize g.1.length = q; lib_nat
    rw [e]; exact Nat.le_refl _

/-- **AND_n as any function F of the MOD_6 gates G forces 3^n <= 2^n prod_g (11 + 18 |L_g|).** -/
theorem junta6 (n : Nat) (G : List BG) (F : List Bool -> Bool)
    (h : forall x : List Bool, x.length = n -> F (gvs G x) = andB x) : 3 ^ n <= 2 ^ n * prd G := by
  apply Nat.le_trans (and_sparse n (shT n G F) (all_shT n G F) (fun x hx => by
    rw [← hx, sum_shT, h x hx, emb_and]))
  exact Nat.mul_le_mul_left _ (len_shT n G F)

end Found.Pnp2501

#print axioms Found.Pnp2501.shannon
#print axioms Found.Pnp2501.all_shT
#print axioms Found.Pnp2501.sum_shT
#print axioms Found.Pnp2501.len_shT
#print axioms Found.Pnp2501.junta6
