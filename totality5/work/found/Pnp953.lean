/-
  T330 piece 953. found/Pnp953 -- the next-state map of the circuit machine, computed (route
  (a)-3, CVP in P_RM, step 10: the mode bits choose among the read, return and gate-bit steps of
  Pnp950, Pnp947 and Pnp944; any other mode string leaves the state as it is).

  L3 X z is X when the mode string of z has exactly three bits and z otherwise. NX z branches on
  the first two mode bits. On every packed state, NX (encZ xl t) = encZ xl (nxt xl t) (nx_val), and
  so the iterates agree with itN (it_val); NX is computed on packed states (cf_NX) and keeps them
  packed (nx_zp).
    * L3, NX; nx_val, nx_zp, it_val, cf_L3, cf_NX.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp950

namespace Found.Pnp953

open Found.Owf9 (tl)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_id)
open Found.Owf275 (cf_tl2)
open Found.Pnp932 (T4 nxt itN)
open Found.Pnp938 (encZ ZP gH gH_val cf_gH)
open Found.Pnp941 (br3 cf_br3)
open Found.Pnp944 (GP gp_val cf_GP)
open Found.Pnp947 (RT rt_val cf_RT)
open Found.Pnp950 (RD rd_val cf_RD)

def L3 (X z : List Bool) : List Bool :=
  br3 (tl (tl (gH z))) (br3 (tl (tl (tl (gH z)))) z z X) (br3 (tl (tl (tl (gH z)))) z z X) z

def NX (z : List Bool) : List Bool :=
  br3 (gH z) (br3 (tl (gH z)) (L3 (RD z) z) (L3 (RT z) z) z) (br3 (tl (gH z)) (L3 (GP z) z) z z) z

theorem nx_val (xl : List Bool) (t : T4) : NX (encZ xl t) = encZ xl (nxt xl t) := by
  obtain ⟨m, c, kb, vs⟩ := t
  unfold NX L3
  rw [gH_val]
  cases m with
  | nil => rfl
  | cons a m =>
    cases m with
    | nil => cases a <;> rfl
    | cons b m =>
      cases m with
      | nil => cases a <;> cases b <;> rfl
      | cons v m =>
        cases m with
        | nil =>
          cases a with
          | false =>
            cases b with
            | false => cases v <;> exact rd_val xl _ c kb vs
            | true => cases v <;> exact rt_val xl _ c vs kb
          | true =>
            cases b with
            | false => cases v <;> exact gp_val xl _ c kb vs
            | true => cases v <;> rfl
        | cons d m => cases a <;> cases b <;> cases v <;> cases d <;> rfl

theorem nx_zp (z : List Bool) (h : ZP z) : ZP (NX z) := by
  obtain ⟨xl, t, e⟩ := h
  rw [e, nx_val]
  exact ⟨xl, _, rfl⟩

theorem it_val (xl : List Bool) : forall (n : Nat) (t : T4), iterL NX n (encZ xl t) = encZ xl (itN xl n t)
  | 0, _ => rfl
  | n + 1, t => by
    show iterL NX n (NX (encZ xl t)) = encZ xl (itN xl n (nxt xl t))
    rw [nx_val]; exact it_val xl n (nxt xl t)

theorem cf_L3 (X : List Bool -> List Bool) (cX : CompF ZP X) : CompF ZP (fun z => L3 (X z) z) := by
  have c2 : CompF ZP (fun z => tl (tl (gH z))) := cf_tl2 ZP _ (cf_tl2 ZP gH cf_gH)
  have c3 : CompF ZP (fun z => tl (tl (tl (gH z)))) := cf_tl2 ZP _ c2
  have cZ : CompF ZP (fun z => z) := cf_id ZP
  exact cf_br3 ZP _ _ _ _ c2 (cf_br3 ZP _ _ _ _ c3 cZ cZ cX) (cf_br3 ZP _ _ _ _ c3 cZ cZ cX) cZ

theorem cf_NX : CompF ZP NX := by
  have c1 : CompF ZP (fun z => tl (gH z)) := cf_tl2 ZP gH cf_gH
  have cZ : CompF ZP (fun z => z) := cf_id ZP
  exact cf_br3 ZP gH _ _ _ cf_gH
    (cf_br3 ZP _ _ _ _ c1 (cf_L3 RD cf_RD) (cf_L3 RT cf_RT) cZ)
    (cf_br3 ZP _ _ _ _ c1 (cf_L3 GP cf_GP) cZ cZ) cZ

end Found.Pnp953

#print axioms Found.Pnp953.nx_val
#print axioms Found.Pnp953.nx_zp
#print axioms Found.Pnp953.it_val
#print axioms Found.Pnp953.cf_L3
#print axioms Found.Pnp953.cf_NX
