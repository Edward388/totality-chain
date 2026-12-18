/-
  T330 piece 1776. found/Pnp1776 -- the block-0 check from three table facts (route (a)-2, PNP_MAP
  note 91 progress 427, completeness step H7-g1): with the delayed program (Pnp1772-1775) the true
  value of block 0 is the constant ((0, empty outputs), (0, 0) skeleton). For the table values tv
  (Pnp1479) with skeleton part skT u = H (u + 1), the block-0 check Z0 (Pnp1771) holds for every set J
  when the goal is a later block (1 <= N) and three table facts of node 0 hold: its pc entry is 0, its
  output cells are empty for every register below the register count, and the skeleton entry of node
  1 is the (0, 0) skeleton (z0_tv). These are the facts the block-0 component of the checker compares.

  z0_tv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1771
import found.Pnp1479

namespace Found.Pnp1776

set_option autoImplicit false

open Found.Pnp752 (V2)
open Found.Pnp743 (gLL)
open Found.Pnp740 (skL)
open Found.Pnp1479 (tv tvF)
open Found.Pnp1771 (Z0 v0)

theorem z0_tv (F : Nat -> List V2 -> V2) (J : Nat -> Bool) (H : Nat -> List (Prod Nat Nat))
    (Acc : V2 -> Bool) (N : Nat) (hN : 1 <= N)
    (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (hF : F 0 [] = ((0, gLL (fun _ => []) nk), skL (fun _ => (0, 0)) nk))
    (hpc : pcT 0 = 0) (hout : forall r, r < nk -> tvF xs k W Ps 0 r = [])
    (hsk : H 1 = skL (fun _ => (0, 0)) nk) :
    Z0 F J (tv xs k W nk Ps pcT (fun u => H (u + 1))) H Acc N := by
  have hg : tv xs k W nk Ps pcT (fun u => H (u + 1)) 0 = F 0 [] := by
    rw [hF]
    show ((pcT 0, gLL (tvF xs k W Ps 0) nk), H 1) = _
    rw [hpc, Found.Pnp752.gLL_congr (tvF xs k W Ps 0) (fun _ => []) nk hout, hsk]
  refine ⟨fun _ => hg, fun _ => ?_, fun e => ?_⟩
  · show H 1 = (match J 0 with
      | true => tv xs k W nk Ps pcT (fun u => H (u + 1)) 0
      | false => F 0 []).2
    cases J 0 with
    | true =>
      show H 1 = (tv xs k W nk Ps pcT (fun u => H (u + 1)) 0).2
      rw [hg, hF]
      exact hsk
    | false =>
      show H 1 = (F 0 []).2
      rw [hF]
      exact hsk
  · rw [<- e] at hN
    exact absurd hN (Nat.not_succ_le_zero 0)

end Found.Pnp1776

#print axioms Found.Pnp1776.z0_tv
