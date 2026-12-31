/-
  T330 piece 3392. found/Pnp3392 -- H67 route (i), near-linear decider, step (c4g-7): the round program assembled.
  roundP is the pop of the table register Tb at address 0 followed by the body block for the bit 0 at 1 and the body
  block for the bit 1 at z1 = eB 1 m s F + 11 (bodyL of Pnp3391); the exit is ex = eB z1 m s F + 11, the end of the
  program. Both blocks sit in roundP (sub_mid), so the Body and jump hypotheses of round_run (Pnp3366) hold, and roundP
  runs the fold of h over the table register within (bodyB L m L (maxR F + 17) + 2) |l0| + 1 steps (round_prog).
    * sub_mid, z1R, exR, roundP, sub0, sub1, round_prog.
  CIC dependence: none.
-/
import found.Pnp3391
import found.Pnp2882
namespace Found.Pnp3392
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

theorem sub_mid (A B C : List Ins) : Sub (A ++ (B ++ C)) A.length B := fun i ins h =>
  (Found.Pnp2882.nthI_app_r A (B ++ C) i).trans (Found.Owf129.nthI_app_l B C i ins h)

/-- the start of the bit-1 block and the exit. -/
def z1R (s m : Nat) (F : List Ins) : Nat := eB 1 m s F + 11
def exR (s m : Nat) (F : List Ins) : Nat := eB (z1R s m F) m s F + 11

/-- **the round program.** -/
def roundP (s S T C Tc U Tb m : Nat) (F : List Ins) : List Ins :=
  .pop Tb (exR s m F) 1 (z1R s m F) ::
    (bodyL 0 1 s S T C Tc U m F false ++ (bodyL 0 (z1R s m F) s S T C Tc U m F true ++ []))

theorem sub0 (s S T C Tc U Tb m : Nat) (F : List Ins) :
    Sub (roundP s S T C Tc U Tb m F) 1 (bodyL 0 1 s S T C Tc U m F false) :=
  sub_mid [.pop Tb (exR s m F) 1 (z1R s m F)] (bodyL 0 1 s S T C Tc U m F false)
    (bodyL 0 (z1R s m F) s S T C Tc U m F true ++ [])

theorem sub1 (s S T C Tc U Tb m : Nat) (F : List Ins) :
    Sub (roundP s S T C Tc U Tb m F) (z1R s m F) (bodyL 0 (z1R s m F) s S T C Tc U m F true) := by
  have h := sub_mid (.pop Tb (exR s m F) 1 (z1R s m F) :: bodyL 0 1 s S T C Tc U m F false)
    (bodyL 0 (z1R s m F) s S T C Tc U m F true) []
  have e : (Ins.pop Tb (exR s m F) 1 (z1R s m F) :: bodyL 0 1 s S T C Tc U m F false).length = z1R s m F :=
    (Nat.add_comm _ 1).trans (bodyL_len 0 1 s S T C Tc U m F false)
  rw [e] at h
  exact h

/-- **the round program runs the fold of h over the table register.** -/
theorem round_prog (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (s S T C Tc U Tb m L : Nat)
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
      n <= (bodyB L m L (maxR F + 17) + 2) * l0.length + 1 /\ Runs (roundP s S T C Tc U Tb m F) n 0 x (exR s m F) y /\
      y S = foldS h v0 l0 /\ y Tb = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i) :=
  Found.Pnp3366.round_run P F e h hF (roundP s S T C Tc U Tb m F) 1 (z1R s m F) 0 (exR s m F) s S T C Tc U Tb m L
    hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU
    (body_of_sub _ 0 1 s S T C Tc U m F false (sub0 s S T C Tc U Tb m F)).1
    (body_of_sub _ 0 (z1R s m F) s S T C Tc U m F true (sub1 s S T C Tc U Tb m F)).1
    rfl
    (body_of_sub _ 0 1 s S T C Tc U m F false (sub0 s S T C Tc U Tb m F)).2
    (body_of_sub _ 0 (z1R s m F) s S T C Tc U m F true (sub1 s S T C Tc U Tb m F)).2
    v0 l0 hG x xS xTb xT xC xTc xU xs

end Found.Pnp3392

#print axioms Found.Pnp3392.sub_mid
#print axioms Found.Pnp3392.sub0
#print axioms Found.Pnp3392.sub1
#print axioms Found.Pnp3392.round_prog
