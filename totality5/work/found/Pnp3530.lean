/-
  T330 piece 3530. found/Pnp3530 -- chain 3, step c5d-13r: the code of an msOf state from the codes of its fields.
  An msOf state is the nested pair (layers, (bounds, (D, (N, moduli)))); by the pair code bound pc (Pnp3486) four
  times its code is at most cG + cG + 2 + (cB + cB + 2 + (cD + cD + 2 + (cN + cN + 2 + c5))) when the five field codes
  are at most cG, cB, cD, cN, c5 (st_code). With the suffix bound tlN_code (Pnp3529) the layer field of every state
  is bounded by the code of the input layer list (st_code_tl).
    * st_code, st_code_tl.
  CIC dependence: none.
-/
import found.Pnp3529
import found.Pnp3486
import found.Pnp3514
namespace Found.Pnp3530
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy)
open Found.Pnp3514 (tlN)

/-- **the code of an msOf state from the codes of its five fields.** -/
theorem st_code (s : Ty.D msTy) (cG cB cD cN c5 : Nat)
    (h1 : (cV (vc (.list glTy) s.1)).length <= cG)
    (h2 : (cV (vc (.list (.prod .nat .nat)) s.2.1)).length <= cB)
    (h3 : (cV (vc .nat s.2.2.1)).length <= cD)
    (h4 : (cV (vc .nat s.2.2.2.1)).length <= cN)
    (h5 : (cV (vc (.list .nat) s.2.2.2.2)).length <= c5) :
    (cV (vc msTy s)).length <= cG + cG + 2 + (cB + cB + 2 + (cD + cD + 2 + (cN + cN + 2 + c5))) :=
  Found.Pnp3486.pc (.list glTy) _ s.1 s.2 cG _ h1
    (Found.Pnp3486.pc (.list (.prod .nat .nat)) _ s.2.1 s.2.2 cB _ h2
      (Found.Pnp3486.pc .nat _ s.2.2.1 s.2.2.2 cD _ h3
        (Found.Pnp3486.pc .nat (.list .nat) s.2.2.2.1 s.2.2.2.2 cN c5 h4 h5)))

/-- the layer field of the j-th state is a suffix of the input layer list, so its code is at most that list's. -/
theorem st_code_tl (L : List (Ty.D glTy)) (s : Ty.D msTy) (j : Nat) (e : s.1 = tlN j L) :
    (cV (vc (.list glTy) s.1)).length <= (cV (vc (.list glTy) L)).length := by
  rw [e]; exact Found.Pnp3529.tlN_code glTy L j

end Found.Pnp3530

#print axioms Found.Pnp3530.st_code
#print axioms Found.Pnp3530.st_code_tl
