/-
  T330 piece 3400. found/Pnp3400 -- H67 route (i), near-linear decider, step (c4g-10): the round program at any address.
  roundAt o is the round program of Pnp3392 placed at address o: the pop of the table register at o, the bit-0 body
  block at o + 1 and the bit-1 body block at z1A o = eB (o + 1) m s F + 11, both jumping back to o; the exit is
  exA o = eB (z1A o) m s F + 11. Inside any program that contains roundAt o at o (Sub), the round runs the fold of h over
  the table register from o to exA o within the bound of round_run (round_at). This lets the round be preceded by a copy
  of the table and followed by the next small program, so that several rounds run in one program.
    * z1A, exA, roundAt, round_at.
  CIC dependence: none.
-/
import found.Pnp3392
namespace Found.Pnp3400
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3362 (eB)
open Found.Pnp3366 (GoodF foldS bodyB)
open Found.Pnp3391 (bodyL body_of_sub bodyL_len)

/-- the start of the bit-1 block and the exit of the round placed at o. -/
def z1A (o s m : Nat) (F : List Ins) : Nat := eB (o + 1) m s F + 11
def exA (o s m : Nat) (F : List Ins) : Nat := eB (z1A o s m F) m s F + 11

/-- **the round program placed at address o.** -/
def roundAt (o s S T C Tc U Tb m : Nat) (F : List Ins) : List Ins :=
  .pop Tb (exA o s m F) (o + 1) (z1A o s m F) ::
    (bodyL o (o + 1) s S T C Tc U m F false ++ bodyL o (z1A o s m F) s S T C Tc U m F true)

/-- **the round runs inside any program that contains it.** -/
theorem round_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o s S T C Tc U Tb m L : Nat) (hsub : Sub prog o (roundAt o s S T C Tc U Tb m F))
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
      n <= (bodyB L m L (maxR F + 17) + 2) * l0.length + 1 /\ Runs prog n o x (exA o s m F) y /\
      y S = foldS h v0 l0 /\ y Tb = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i) := by
  have hpop : Found.Pnp20.nthI prog o = some (.pop Tb (exA o s m F) (o + 1) (z1A o s m F)) := hsub 0 _ rfl
  have hrest : Sub prog (o + 1) (bodyL o (o + 1) s S T C Tc U m F false ++ bodyL o (z1A o s m F) s S T C Tc U m F true) :=
    Found.Owf129.sub_app_r prog o [.pop Tb (exA o s m F) (o + 1) (z1A o s m F)] _ hsub
  have h0 := Found.Owf129.sub_app_l prog (o + 1) _ _ hrest
  have h1 := Found.Owf129.sub_app_r prog (o + 1) _ _ hrest
  rw [bodyL_len o (o + 1) s S T C Tc U m F false] at h1
  have b0 := body_of_sub prog o (o + 1) s S T C Tc U m F false h0
  have b1 := body_of_sub prog o (z1A o s m F) s S T C Tc U m F true h1
  exact Found.Pnp3366.round_run P F e h hF prog (o + 1) (z1A o s m F) o (exA o s m F) s S T C Tc U Tb m L
    hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU
    b0.1 b1.1 hpop b0.2 b1.2 v0 l0 hG x xS xTb xT xC xTc xU xs

end Found.Pnp3400

#print axioms Found.Pnp3400.round_at
