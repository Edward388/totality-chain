/-
  T330 piece 3619. found/Pnp3619 -- H67 route (i), step 8f-7y (path P6, start state): the seedless start state as one
  program on 1^lg.
  With the item list of Pnp3618, the start state of the decider loop (Sl3455.v0F at the parameters L, l, M of Pnp3618,
  hh = 0 and the empty pair list) is a tuple of unary numbers, zero strings and the item list, so it is one program
  hVU on the unary input (cf_hVU). On 1^(n+1) it is exactly v0F n L l M 0 g (n+1) [] for every g, since the seedless
  items do not read g (hVU_val). The three copies of the zero string used along the chain agree (zsA here, Pnp3147.zs_eq).
    * zsA, Iz, Cz, hVU, cf_hVU, hVU_val.
  CIC dependence: none.
-/
import found.Pnp3618
import found.Owf280
import found.Sl3455
import found.Pnp3147
namespace Found.Pnp3619
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp3 (pe)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Owf220 (IsU cf_poly)
open Found.Pnp614 (cList)
open Found.Pnp3112 (seedL)
open Found.Pnp3612 (iP)
open Found.Pnp3618 (pL pl pM Lz lz Mz)

theorem zsA : forall k : Nat, Found.Owf20.zs k = Found.Pnp625.zs k
  | 0 => rfl
  | k + 1 => congrArg (List.cons false) (zsA k)

/-- the item list on 1^lg. -/
def Iz (a : Nat) (z : List Bool) : List Bool := cList (fun x => x) (seedL (iP (Lz a z) (lz a z)) (Mz a z))

/-- the shared context with hh = 0 and no pairs. -/
def Cz (a : Nat) (z : List Bool) : List Bool :=
  enc (tr 0) (enc (tr (lz a z * Lz a z)) (enc (tr (lz a z)) (enc (enc (tr z.length) (enc (tr (Lz a z)) (enc (tr 0) [])))
    (enc (false :: Found.Owf20.zs (lz a z * Lz a z)) []))))

/-- the start state. -/
def hVU (a : Nat) (z : List Bool) : List Bool :=
  enc (tr ((Iz a z).length + 1)) (enc [] (enc (Found.Owf20.zs z.length) (enc (Cz a z) (enc (Iz a z) (enc [] [])))))

theorem cf_hVU (a : Nat) : CompF IsU (hVU a) := by
  have cI : CompF IsU (Iz a) := Found.Pnp3618.cf_items a
  have cIc : CompF IsU (fun z => tr ((Iz a z).length + 1)) :=
    Found.Pnp3343.cfa IsU (fun z => (Iz a z).length) (fun _ => 1) (Found.Pnp2196.cf_len IsU (Iz a) cI) (Found.Pnp3343.cfk IsU 1)
  have cN : CompF IsU (fun _ => []) := Found.Pnp271.cf_const IsU []
  have cZ : CompF IsU (fun z => Found.Owf20.zs z.length) := Found.Owf280.cf_zsU
  have cLl : CompF IsU (fun z => tr (lz a z * Lz a z)) := Found.Pnp3343.cfm IsU (lz a) (Lz a) (cf_poly (pl a)) (cf_poly (pL a))
  have cP : CompF IsU (fun z => tr (lz a z * Lz a z + 1)) :=
    Found.Pnp3343.cfa IsU (fun z => lz a z * Lz a z) (fun _ => 1) cLl (Found.Pnp3343.cfk IsU 1)
  have cZ2' : CompF IsU (fun z => Found.Owf20.zs (tr (lz a z * Lz a z + 1)).length) :=
    cf_comp IsU IsU (fun z => tr (lz a z * Lz a z + 1)) (fun y => Found.Owf20.zs y.length) cP Found.Owf280.cf_zsU
      (fun z _ => Exists.intro _ rfl)
  have cZ2 : CompF IsU (fun z => false :: Found.Owf20.zs (lz a z * Lz a z)) :=
    cf_ext IsU _ _ cZ2' (fun z _ => by rw [tr_len]; rfl)
  have cLen : CompF IsU (fun z => tr z.length) := Found.Owf222.cf_len IsU
  have cl : CompF IsU (fun z => tr (lz a z)) := cf_poly (pl a)
  have cL : CompF IsU (fun z => tr (Lz a z)) := cf_poly (pL a)
  have c0 : CompF IsU (fun _ => tr 0) := Found.Pnp3343.cfk IsU 0
  have cC : CompF IsU (Cz a) :=
    cf_cons2 IsU _ _ c0 (cf_cons2 IsU _ _ cLl (cf_cons2 IsU _ _ cl (cf_cons2 IsU _ _
      (cf_cons2 IsU _ _ cLen (cf_cons2 IsU _ _ cL (cf_cons2 IsU _ _ c0 cN))) (cf_cons2 IsU _ _ cZ2 cN))))
  exact cf_cons2 IsU _ _ cIc (cf_cons2 IsU _ _ cN (cf_cons2 IsU _ _ cZ (cf_cons2 IsU _ _ cC
    (cf_cons2 IsU _ _ cI (cf_cons2 IsU _ _ cN cN)))))

/-- **on 1^(n+1) the program gives the seedless start state, for every g.** -/
theorem hVU_val (a n : Nat) (g : Nat -> List (List Bool)) :
    hVU a (tr (n + 1)) = Found.Sl3455.v0F n (pe (pL a) (n + 1)) (pe (pl a) (n + 1)) (pe (pM a) (n + 1)) 0 g (n + 1) [] := by
  show enc (tr ((cList (fun x => x) (seedL (iP (pe (pL a) (tr (n + 1)).length) (pe (pl a) (tr (n + 1)).length))
      (pe (pM a) (tr (n + 1)).length))).length + 1))
    (enc [] (enc (Found.Owf20.zs (tr (n + 1)).length)
      (enc (enc (tr 0) (enc (tr (pe (pl a) (tr (n + 1)).length * pe (pL a) (tr (n + 1)).length))
        (enc (tr (pe (pl a) (tr (n + 1)).length)) (enc (enc (tr (tr (n + 1)).length) (enc (tr (pe (pL a) (tr (n + 1)).length)) (enc (tr 0) [])))
          (enc (false :: Found.Owf20.zs (pe (pl a) (tr (n + 1)).length * pe (pL a) (tr (n + 1)).length)) [])))))
        (enc (cList (fun x => x) (seedL (iP (pe (pL a) (tr (n + 1)).length) (pe (pl a) (tr (n + 1)).length))
          (pe (pM a) (tr (n + 1)).length))) (enc [] []))))) = _
  rw [tr_len, zsA (n + 1), Found.Pnp3147.zs_eq]
  rfl

end Found.Pnp3619

#print axioms Found.Pnp3619.zsA
#print axioms Found.Pnp3619.cf_hVU
#print axioms Found.Pnp3619.hVU_val
