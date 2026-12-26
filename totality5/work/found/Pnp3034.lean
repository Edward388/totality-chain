/-
  T330 piece 3034. found/Pnp3034 -- chain 3, step C3-7 s4 (TLA7): the restriction rs k a and orRest k f on tokens.
  rs k a fixes the variables i < k to the constants nthB a i and shifts the others down by k; each node is changed on
  its own, but one variable token becomes two tokens (a constant is an empty AND or OR). So on postfix tokens it is a
  flat map rsTk k a over single tokens (tk_rs, mutual induction). orRest k f, the OR of these restrictions over all
  assignments a of length k, then has the tokens foldTk of the restricted token lists with cons tokens between and the
  OR token at the end (tk_orRest).
    * tokRs, rsTk, tk_rs, tkL_rs, tk_rs0, foldTk, tk_toAFL, tk_orRest.
  CIC dependence: none.
-/
import found.Pnp3032
import lib.acc.AccRestrict
namespace Found.Pnp3034
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp3023 (tkA tkAL)
open Found.Pnp3032 (appL tk_app)
open LibAccRestrict (rs rsL cst toAFL orRest allBits)
open LibAccLayerC (nthB)

/-- the restriction on one token. -/
def tokRs (k : Nat) (a : List Bool) : Nat × Nat -> List (Nat × Nat)
  | (0, i) => cond (Nat.blt i k) [(5, 0), (cond (nthB a i) 2 3, 0)] [(0, i - k)]
  | (t + 1, x) => [(t + 1, x)]

def rsTk (k : Nat) (a : List Bool) : List (Nat × Nat) -> List (Nat × Nat)
  | [] => []
  | t :: l => appL (tokRs k a t) (rsTk k a l)

mutual
/-- **the restriction commutes with the tokens.** -/
theorem tk_rs (k : Nat) (a : List Bool) : forall (f : AF) (r : List (Nat × Nat)),
    tkA (rs k a f) (rsTk k a r) = rsTk k a (tkA f r)
  | .var i, r => by
    show tkA (match Nat.blt i k with | true => cst (nthB a i) | false => AF.var (i - k)) (rsTk k a r) =
      appL (cond (Nat.blt i k) [(5, 0), (cond (nthB a i) 2 3, 0)] [(0, i - k)]) (rsTk k a r)
    generalize Nat.blt i k = b
    cases b with
    | false => rfl
    | true =>
      show tkA (cst (nthB a i)) (rsTk k a r) = (5, 0) :: (cond (nthB a i) 2 3, 0) :: rsTk k a r
      generalize nthB a i = c
      cases c <;> rfl
  | .neg f, r => tk_rs k a f ((1, 0) :: r)
  | .andG l, r => tkL_rs k a l ((2, 0) :: r)
  | .orG l, r => tkL_rs k a l ((3, 0) :: r)
  | .modG m l, r => tkL_rs k a l ((4, m) :: r)
theorem tkL_rs (k : Nat) (a : List Bool) : forall (l : AFL) (r : List (Nat × Nat)),
    tkAL (rsL k a l) (rsTk k a r) = rsTk k a (tkAL l r)
  | .nil, _ => rfl
  | .cons f l, r => by
    show tkAL (rsL k a l) (tkA (rs k a f) (rsTk k a ((6, 0) :: r))) = _
    rw [tk_rs k a f, tkL_rs k a l]; rfl
end

theorem tk_rs0 (k : Nat) (a : List Bool) (f : AF) : tkA (rs k a f) [] = rsTk k a (tkA f []) :=
  tk_rs k a f []

/-- the tokens of a list of formulas, from their token lists. -/
def foldTk : List (List (Nat × Nat)) -> List (Nat × Nat) -> List (Nat × Nat)
  | [], s => (5, 0) :: s
  | t :: ts, s => foldTk ts (appL t ((6, 0) :: s))

theorem tk_toAFL {A : Type} (g : A -> AF) : forall (as : List A) (s : List (Nat × Nat)),
    tkAL (toAFL (LibAccFqRounds.mapL g as)) s = foldTk (LibAccFqRounds.mapL (fun a => tkA (g a) []) as) s
  | [], _ => rfl
  | a :: as, s => by
    show tkAL (toAFL (LibAccFqRounds.mapL g as)) (tkA (g a) ((6, 0) :: s)) =
      foldTk (LibAccFqRounds.mapL (fun a => tkA (g a) []) as) (appL (tkA (g a) []) ((6, 0) :: s))
    rw [tk_toAFL g as, ← tk_app (g a) [] ((6, 0) :: s)]; rfl

/-- **the tokens of orRest k f from the tokens of f.** -/
theorem tk_orRest (k : Nat) (f : AF) :
    tkA (orRest k f) [] = foldTk (LibAccFqRounds.mapL (fun a => rsTk k a (tkA f [])) (allBits k)) [(3, 0)] := by
  show tkAL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) (allBits k))) [(3, 0)] = _
  rw [tk_toAFL]
  exact congrArg (fun F => foldTk F [(3, 0)]) (map_congr _ _ (fun a => tk_rs0 k a f) (allBits k))
where
  map_congr {A B : Type} (g h : A -> B) (e : forall a, g a = h a) : forall l : List A,
      LibAccFqRounds.mapL g l = LibAccFqRounds.mapL h l
    | [] => rfl
    | a :: l => by show g a :: LibAccFqRounds.mapL g l = h a :: LibAccFqRounds.mapL h l; rw [e a, map_congr g h e l]

end Found.Pnp3034

#print axioms Found.Pnp3034.tk_rs
#print axioms Found.Pnp3034.tkL_rs
#print axioms Found.Pnp3034.tk_rs0
#print axioms Found.Pnp3034.tk_toAFL
#print axioms Found.Pnp3034.tk_orRest
