/-
  T330 piece 3620. found/Pnp3620 -- H67 route (i), step 8f-7z (path P6, start state): the start programs FV and FK.
  The decider gets the parameters as false :: 1^lg. Dropping the first bit gives 1^lg, so the seedless start state of
  Pnp3619 and the zero string of length N = L l are programs on these inputs (cf_hVz, cf_hKz) with the values the decider
  theorems ask for: hVz (false :: 1^(n+1)) = v0F n L l M 0 g (n+1) [] for every g (hVz_val), and
  hKz (false :: 1^lg) = replicate (L l) false (hKz_val). Both are register programs with a polynomial clock (rmd_V, rmd_K).
    * PU, rep_tr, pN, hVz, hKz, cf_tlU, tl_U, cf_hVz, cf_hKz, hVz_val, hKz_val, rmd_V, rmd_K.
  CIC dependence: none.
-/
import found.Pnp3619
import found.Pnp3478
namespace Found.Pnp3620
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp3 (PE pe)
open Found.Owf9 (tl)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf220 (IsU cf_poly)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3618 (pL pl pM)

/-- the parameter inputs false :: 1^lg. -/
def PU (z : List Bool) : Prop := Exists fun n : Nat => z = false :: List.replicate n true

theorem rep_tr : forall n : Nat, List.replicate n true = tr n
  | 0 => rfl
  | n + 1 => congrArg (List.cons true) (rep_tr n)

/-- N = L l. -/
def pN (a : Nat) : PE := .mul (pL a) (pl a)

def hVz (a : Nat) (z : List Bool) : List Bool := Found.Pnp3619.hVU a (tl z)
def hKz (a : Nat) (z : List Bool) : List Bool := Found.Owf20.zs (pe (pN a) (tl z).length)

theorem cf_tlU : CompF PU tl :=
  Found.Owf219.cf_mono (fun _ => True) PU tl (Found.Owf275.cf_tl2 _ (fun z => z) (Found.Owf219.cf_id _)) (fun _ _ => True.intro)

theorem tl_U (z : List Bool) (hz : PU z) : IsU (tl z) :=
  match hz with
  | Exists.intro n e => by rw [e]; exact Exists.intro n (rep_tr n)

theorem cf_hVz (a : Nat) : CompF PU (hVz a) :=
  cf_comp PU IsU tl (Found.Pnp3619.hVU a) cf_tlU (Found.Pnp3619.cf_hVU a) tl_U

theorem cf_hKz (a : Nat) : CompF PU (hKz a) := by
  have c1 : CompF IsU (fun z => Found.Owf20.zs (tr (pe (pN a) z.length)).length) :=
    cf_comp IsU IsU (fun z => tr (pe (pN a) z.length)) (fun y => Found.Owf20.zs y.length) (cf_poly (pN a)) Found.Owf280.cf_zsU
      (fun _ _ => Exists.intro _ rfl)
  have c2 : CompF IsU (fun z => Found.Owf20.zs (pe (pN a) z.length)) := cf_ext IsU _ _ c1 (fun z _ => by rw [tr_len])
  exact cf_comp PU IsU tl (fun z => Found.Owf20.zs (pe (pN a) z.length)) cf_tlU c2 tl_U

/-- **the start state, for every g.** -/
theorem hVz_val (a n : Nat) (g : Nat -> List (List Bool)) :
    hVz a (false :: List.replicate (n + 1) true) =
      Found.Sl3455.v0F n (pe (pL a) (n + 1)) (pe (pl a) (n + 1)) (pe (pM a) (n + 1)) 0 g (n + 1) [] := by
  show Found.Pnp3619.hVU a (List.replicate (n + 1) true) = _
  rw [rep_tr]
  exact Found.Pnp3619.hVU_val a n g

/-- **the zero string of length L l.** -/
theorem hKz_val (a lg : Nat) :
    hKz a (false :: List.replicate lg true) = List.replicate (pe (pL a) lg * pe (pl a) lg) false := by
  show Found.Owf20.zs (pe (pN a) (List.replicate lg true).length) = _
  rw [rep_tr, tr_len, Found.Pnp3478.zs_rep]
  rfl

theorem rmd_V (a : Nat) : Exists fun F => Exists fun e => CompRMD PU F e (hVz a) := Found.Pnp3352.rm_of_cf PU (hVz a) (cf_hVz a)
theorem rmd_K (a : Nat) : Exists fun F => Exists fun e => CompRMD PU F e (hKz a) := Found.Pnp3352.rm_of_cf PU (hKz a) (cf_hKz a)

end Found.Pnp3620

#print axioms Found.Pnp3620.rep_tr
#print axioms Found.Pnp3620.cf_tlU
#print axioms Found.Pnp3620.tl_U
#print axioms Found.Pnp3620.cf_hVz
#print axioms Found.Pnp3620.cf_hKz
#print axioms Found.Pnp3620.hVz_val
#print axioms Found.Pnp3620.hKz_val
#print axioms Found.Pnp3620.rmd_V
#print axioms Found.Pnp3620.rmd_K
