/-
  T330 piece 433. found/Pnp433 -- the code of a sequence path has fewer stars by the number of
  block variables (route W, algorithmic side: seventh counting piece of the extended switching
  lemma).

  Pnp366.code_stars for block chains over a sequence of DNFs: the variables written by the code
  sigsS bss are exactly allBS bss (fsts_sigsS), so a restriction vector with l stars whose chain
  over the sequence has distinct block variables below n gives a code with l - |allBS bss| stars
  (codeS_stars); the block variables are free by Pnp428.chainS_free.
    * fsts_sigsS, len_sigsS, codeS_stars.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp432

namespace Found.Pnp433

open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp362 (Blocks)
open Found.Pnp364 (fsts fsts_len mem_fsts)
open Found.Pnp365 (get vecFrom vec_get)
open Found.Pnp366 (stars DistV stars_updL fsts_app fsts_sigs)
open Found.Pnp428 (ChainS sigsS allBS chainS_free)

theorem fsts_sigsS : forall bss : List Blocks, fsts (sigsS bss) = allBS bss
  | [] => rfl
  | bs :: bss => by
    show fsts (Found.Pnp362.sigs bs ++ sigsS bss) = Found.Pnp362.allB bs ++ allBS bss
    rw [fsts_app, fsts_sigs, fsts_sigsS bss]

theorem len_sigsS (bss : List Blocks) : (sigsS bss).length = (allBS bss).length := by
  rw [← fsts_len (sigsS bss), fsts_sigsS]

/-- The code of a sequence path has |allBS bss| fewer stars. -/
theorem codeS_stars (Ds : List DNF) (v : List (Option Bool)) (n : Nat) (hv : v.length = n)
    (bss : List Blocks) (c : ChainS Ds (get v) bss) (hd : DistV (allBS bss))
    (hn : forall u, u ∈ allBS bss -> u < n) :
    stars (vecFrom (updL (get v) (sigsS bss)) 0 n) + (allBS bss).length = stars v := by
  have e := fsts_sigsS bss
  have hm : forall x, x ∈ sigsS bss -> x.1 ∈ allBS bss := fun x hx => by
    rw [← e]; exact mem_fsts _ x hx
  rw [← len_sigsS bss, stars_updL n (sigsS bss) (get v) (by rw [e]; exact hd)
    (fun x hx => chainS_free bss Ds (get v) c x.1 (hm x hx))
    (fun x hx => hn x.1 (hm x hx)), ← hv, vec_get v]

end Found.Pnp433

#print axioms Found.Pnp433.fsts_sigsS
#print axioms Found.Pnp433.len_sigsS
#print axioms Found.Pnp433.codeS_stars
