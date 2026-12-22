/-
  T330 piece 2539. found/Pnp2539 -- chain 6-7, RedPP step 5c: the instance of one witness length.
  Let C compute the verifier V on strings of length m = |encF n| + l (output wire o). For an input x of length n the
  CNF wl C o n l x is the Tseitin translation of the normalized circuit (Pnp2535) with the output unit clause and the
  unit clauses of the template encF n filled with x (Pnp2533, Pnp2537). It is satisfiable exactly when some witness
  of length l is accepted (wl_sat): kp_sat, then nC_val, then suffix_iff, then enc_fill. Its Sigma_3 encoding at width
  W is a fixed template filled with x (wl_fill), and sg of it decides the same thing at a width where it is well
  formed (wl_sg).
    * mOf, wl, len_enc, wl_sat, wl_fill, wl_sg.
  CIC dependence: none.
-/
import found.Pnp2537
namespace Found.Pnp2539
set_option autoImplicit false
open LibAccCoEdCnf (Lit cnfT)
open LibAccBinCnf (fillB fill cst tCnfB)
open LibAccSig3Bin (shiftF encSig3 hdr WF)
open Found.Pnp191 (asg)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp2533 (unitsF kp_sat tmplKS encK_fill sg_kp)
open Found.Pnp2535 (nC nO nO_lt nC_val)
open Found.Pnp2537 (patL encF suffix_iff enc_fill len_map')

def mOf (n l : Nat) : Nat := (encF n).length + l

/-- The CNF of one witness length. -/
def wl (C : Circ) (o n l : Nat) (x : List Bool) : List (List Lit) :=
  Found.Pnp2531.KC (nC (mOf n l) C) (nO C o) ++ unitsF (asg x) (patL (encF n)) (mOf n l)

theorem len_enc (x w : List Bool) : (Found.Pnp4.enc x w).length = (encF x.length).length + w.length := by
  rw [enc_fill, Found.Pnp650.len_app, len_map']

/-- **The CNF is satisfiable exactly when some witness of length l is accepted.** -/
theorem wl_sat (V : List Bool -> Bool) (C : Circ) (o n l : Nat)
    (hC : forall z : List Bool, z.length = mOf n l -> rdW (evalC (asg z) C) o = V z) (x : List Bool) (hx : x.length = n) :
    (Exists fun a : Prod Nat Nat -> Bool => cnfT a (wl C o n l x) = true) <->
    Exists fun w : List Bool => w.length = l /\ V (Found.Pnp4.enc x w) = true := by
  refine (kp_sat (asg x) (nC (mOf n l) C) (nO C o) (nO_lt _ C o) (patL (encF n)) (mOf n l)).trans ?_
  have e1 : (Exists fun u : Nat -> Bool => Found.Pnp2533.Follows (asg x) (patL (encF n)) (mOf n l) u /\
      rdW (evalC u (nC (mOf n l) C)) (nO C o) = true) <->
      (Exists fun u : Nat -> Bool => Found.Pnp2533.Follows (asg x) (patL (encF n)) ((encF n).length + l) u /\
      rdW (evalC (Found.Pnp2535.tr ((encF n).length + l) u) C) o = true) :=
    ⟨fun ⟨u, hf, hv⟩ => ⟨u, hf, (nC_val u _ C o).symm.trans hv⟩, fun ⟨u, hf, hv⟩ => ⟨u, hf, (nC_val u _ C o).trans hv⟩⟩
  refine e1.trans ((suffix_iff (asg x) (encF n) l (fun u => rdW (evalC u C) o = true)
    (fun u u' h hu => by
      have e : evalC u C = evalC u' C := Found.Pnp2531.acc_cong u u' h C []
      show rdW (evalC u' C) o = true
      rw [← e]; exact hu)).trans ?_)
  constructor
  · intro ⟨w, hw, hv⟩
    refine ⟨w, hw, ?_⟩
    have ez : Found.Pnp4.enc x w = LibAccMcsp.mapB (fillB (asg x)) (encF n) ++ w := by rw [enc_fill, hx]
    have hl : (Found.Pnp4.enc x w).length = mOf n l := by rw [len_enc, hx, hw]; rfl
    rw [← hC _ hl, ez]; exact hv
  · intro ⟨w, hw, hv⟩
    refine ⟨w, hw, ?_⟩
    have ez : Found.Pnp4.enc x w = LibAccMcsp.mapB (fillB (asg x)) (encF n) ++ w := by rw [enc_fill, hx]
    have hl : (Found.Pnp4.enc x w).length = mOf n l := by rw [len_enc, hx, hw]; rfl
    show rdW (evalC (asg (LibAccMcsp.mapB (fillB (asg x)) (encF n) ++ w)) C) o = true
    rw [← ez, hC _ hl]; exact hv

/-- **Projection**: the Sigma_3 encoding is a fixed template filled with x. -/
theorem wl_fill (C : Circ) (o n l W : Nat) (x : List Bool) :
    encSig3 W (shiftF (wl C o n l x)) =
      fill (asg x) (cst (hdr W) ++ tCnfB W (tmplKS (nC (mOf n l) C) (nO C o) (patL (encF n)) (mOf n l))) :=
  encK_fill (asg x) _ _ _ _ W

/-- **sg of the encoding decides whether a witness of length l is accepted** (at a width where it is well formed). -/
theorem wl_sg (V : List Bool -> Bool) (C : Circ) (o n l W : Nat)
    (hC : forall z : List Bool, z.length = mOf n l -> rdW (evalC (asg z) C) o = V z) (x : List Bool) (hx : x.length = n)
    (hw : WF W (shiftF (wl C o n l x))) :
    Found.Pnp2525.sg (encSig3 W (shiftF (wl C o n l x))) = true <->
    Exists fun w : List Bool => w.length = l /\ V (Found.Pnp4.enc x w) = true :=
  (sg_kp (asg x) _ _ (nO_lt _ C o) _ _ W hw).trans
    ((kp_sat (asg x) _ _ (nO_lt _ C o) _ _).symm.trans (wl_sat V C o n l hC x hx))

end Found.Pnp2539

#print axioms Found.Pnp2539.len_enc
#print axioms Found.Pnp2539.wl_sat
#print axioms Found.Pnp2539.wl_fill
#print axioms Found.Pnp2539.wl_sg
