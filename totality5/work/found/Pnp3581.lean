/-
  T330 piece 3581. found/Pnp3581 -- H67 route (i), step 8f-6e: the round program with no clock at any address.
  roundAtD o is the round of Pnp3579 placed at o: the pop of the table register at o, the bit-0 body block with no clock
  at o + 1 and the bit-1 block at z1AD o = eD (o + 1) F + 11, both jumping back to o; the exit is exAD o = eD (z1AD o) F + 11.
  Inside any program that contains roundAtD o at o, the round runs the fold of h over the table register from o to exAD o
  within the bound of roundD_run (roundD_at). The program depends only on the registers and on F, not on any budget.
    * z1AD, exAD, roundAtD, roundD_at.
  CIC dependence: none.
-/
import found.Pnp3580
namespace Found.Pnp3581
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3366 (GoodF foldS)
open Found.Pnp3578 (eD)
open Found.Pnp3579 (bodyBD)
open Found.Pnp3580 (bodyLD bodyD_of_sub bodyLD_len)

/-- the start of the bit-1 block and the exit of the round with no clock placed at o. -/
def z1AD (o : Nat) (F : List Ins) : Nat := eD (o + 1) F + 11
def exAD (o : Nat) (F : List Ins) : Nat := eD (z1AD o F) F + 11

/-- **the round program with no clock placed at address o.** -/
def roundAtD (o s S T C Tc U Tb : Nat) (F : List Ins) : List Ins :=
  .pop Tb (exAD o F) (o + 1) (z1AD o F) ::
    (bodyLD o (o + 1) s S T C Tc U F false ++ bodyLD o (z1AD o F) s S T C Tc U F true)

/-- **the round with no clock runs inside any program that contains it.** -/
theorem roundD_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o s S T C Tc U Tb m L : Nat) (hsub : Sub prog o (roundAtD o s S T C Tc U Tb F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (v0 l0 : List Bool) (hG : GoodF P e h m L v0 l0) (x : Nat -> List Bool)
    (xS : x S = v0) (xTb : x Tb = l0) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= (bodyBD L m L (maxR F + 17) + 2) * l0.length + 1 /\ Runs prog n o x (exAD o F) y /\
      y S = foldS h v0 l0 /\ y Tb = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i) := by
  have hpop : Found.Pnp20.nthI prog o = some (.pop Tb (exAD o F) (o + 1) (z1AD o F)) := hsub 0 _ rfl
  have hrest : Sub prog (o + 1) (bodyLD o (o + 1) s S T C Tc U F false ++ bodyLD o (z1AD o F) s S T C Tc U F true) :=
    Found.Owf129.sub_app_r prog o [.pop Tb (exAD o F) (o + 1) (z1AD o F)] _ hsub
  have h0 := Found.Owf129.sub_app_l prog (o + 1) _ _ hrest
  have h1 := Found.Owf129.sub_app_r prog (o + 1) _ _ hrest
  rw [bodyLD_len o (o + 1) s S T C Tc U F false] at h1
  have b0 := bodyD_of_sub prog o (o + 1) s S T C Tc U F false h0
  have b1 := bodyD_of_sub prog o (z1AD o F) s S T C Tc U F true h1
  exact Found.Pnp3579.roundD_run P F e h hF prog (o + 1) (z1AD o F) o (exAD o F) s S T C Tc U Tb m L
    hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU
    b0.1 b1.1 hpop b0.2 b1.2 v0 l0 hG x xS xTb xT xC xTc xU xs

end Found.Pnp3581

#print axioms Found.Pnp3581.roundD_at
