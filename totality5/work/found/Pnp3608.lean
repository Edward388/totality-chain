/-
  T330 piece 3608. found/Pnp3608 -- H67 route (i), step 8f-7n (path P6): the seedless counter separates the gap.
  For the code set S = SxG (CdW n L L f) l L q of the counter (Pnp2663, Pnp2665) and an honest input X whose field 7
  is tr (r lw), the single test Phi of Pnp3605 answers the counter's gap with no seed family:
  if S is large (|S| >= 2^m 2^c and the Lautemann inequality of Pnp3597) and r lw <= |X|, then Phi X = true
  (phi_big: the r covering shifts, laid end to end, are windows of one shift string, Pnp3607 win_join);
  if S is small (|S| 2^c <= 2^m) and r lw + 1 < 2^c, then Phi X = false (phi_small: any shift string has at most
  r lw + 1 windows, too few by hit_small).
    * phi_big, phi_small.
  CIC dependence: none.
-/
import found.Pnp3607
namespace Found.Pnp3608
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf19 (xorL)
open Found.Owf37 (tk dp)
open Found.Owf1 (count beqL)
open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Pnp3604 (W0 fld)
open Found.Pnp3605 (Phi)
open Found.Pnp3606 (hon)

/-- **large code set: the seedless counter says yes.** -/
theorem phi_big (n L l m c r : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (P : List Bool)
    (hS : forall x, InL x (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) -> x.length = l * L + 1)
    (hD : Found.Owf8.sumL (fun x => count (fun x' => beqL x' x) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q))
      (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) =
      count (fun _ => true) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q))
    (hK : pow2 m * pow2 c <= count (fun _ => true) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q))
    (hr : 2 ^ (m * (l * L + 1) + m) * (2 ^ (m * (l * L + 1) + m)) ^ r <
      (2 ^ (m * (l * L + 1) + m)) ^ r * (2 ^ c) ^ r)
    (hx : r * (m * (l * L + 1) + m) <= (hon l L n m
        (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
        (false :: Found.Pnp2654.zs (l * L)) (enc (tr (r * (m * (l * L + 1) + m))) P)).length) :
    Phi (hon l L n m
        (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
        (false :: Found.Pnp2654.zs (l * L)) (enc (tr (r * (m * (l * L + 1) + m))) P)) = true := by
  match Found.Pnp3597.hit_big m (l * L + 1) c r _ hS hD hK hr with
  | ⟨ssL, hlen, hmem, hcov⟩ =>
    have hJ : (Found.Pnp3607.joinL ssL).length = r * (m * (l * L + 1) + m) := by
      rw [Found.Pnp3607.join_len _ ssL hmem, hlen]
    refine (Found.Pnp3605.Phi_iff _).2 ⟨Found.Pnp3607.joinL ssL, by rw [hJ]; exact hx, ?_, ?_⟩
    · rw [hJ, Found.Pnp3607.fld7, Found.Owf147.tr_len]
    · intro g hg hgl
      have hl : g.length = m * (l * L + 1) + m := by rw [hgl, Found.Pnp3606.fld6, Found.Owf147.tr_len]
      have hin := hcov g (Found.Pnp2668.mem_allBits _ g hl)
      match Found.Pnp3607.win_join _ _ g ssL hmem hin with
      | ⟨o, ho, hh⟩ =>
        refine ⟨tr o, ?_, ?_⟩
        · rw [Found.Owf147.tr_len]
          refine Nat.le_trans ?_ (Found.Pnp983.le_enc _ _)
          refine Nat.le_trans ?_ (Found.Pnp242.len_enc _ _)
          exact Nat.le_trans (Nat.le_add_right o _) ho
        · refine (Found.Pnp3606.W0_hon n L l m f q _ _ g (tr o) hl).2 ⟨?_, ?_⟩
          · rw [Found.Owf147.tr_len]; exact ho
          · rw [Found.Owf147.tr_len]; exact hh

/-- **small code set: the seedless counter says no.** -/
theorem phi_small (n L l m c r : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (P : List Bool)
    (hS : forall x, InL x (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) -> x.length = l * L + 1)
    (hK : count (fun _ => true) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) * pow2 c <= pow2 m)
    (hc : r * (m * (l * L + 1) + m) + 1 < 2 ^ c) :
    Phi (hon l L n m
        (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
        (false :: Found.Pnp2654.zs (l * L)) (enc (tr (r * (m * (l * L + 1) + m))) P)) = false := by
  cases e : Phi (hon l L n m
        (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
        (false :: Found.Pnp2654.zs (l * L)) (enc (tr (r * (m * (l * L + 1) + m))) P)) with
  | false => rfl
  | true =>
    match (Found.Pnp3605.Phi_iff _).1 e with
    | ⟨ss, _, hss, hall⟩ =>
      have hR : ss.length = r * (m * (l * L + 1) + m) := by
        rw [hss, Found.Pnp3607.fld7, Found.Owf147.tr_len]
      let lw := m * (l * L + 1) + m
      let W := Found.Pnp3607.winsL lw ss (r * lw + 1)
      have hWl : W.length < 2 ^ c := Nat.lt_of_le_of_lt (Found.Pnp3607.wins_len lw ss _) hc
      match Found.Pnp3597.hit_small m (l * L + 1) c _ hS hK W (Found.Pnp3607.wins_ok lw ss _) hWl with
      | ⟨g, hgm, hno⟩ =>
        have hgl : g.length = lw := Found.Pnp8.allBits_len _ g (Found.Pnp193.inL_of_mem g _ hgm)
        have hg6 : g.length = (fld 6 (hon l L n m
            (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
            (false :: Found.Pnp2654.zs (l * L)) (enc (tr (r * lw)) P))).length := by
          rw [Found.Pnp3606.fld6, Found.Owf147.tr_len]; exact hgl
        have hgb : g.length <= (enc (hon l L n m
            (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
            (false :: Found.Pnp2654.zs (l * L)) (enc (tr (r * lw)) P)) ss).length := by
          rw [hgl]
          exact Nat.le_trans (Found.Pnp3607.hon_lw _ _ _ _ _ _ _) (Found.Pnp983.le_enc _ _)
        match hall g hgb hg6 with
        | ⟨u, _, hw⟩ =>
          have hh := (Found.Pnp3606.W0_hon n L l m f q _ ss g u hgl).1 hw
          have hlt : u.length < r * lw + 1 := by
            refine Nat.lt_succ_of_le ?_
            rw [← hR]
            exact Nat.le_trans (Nat.le_add_right _ _) hh.1
          have hmem := Found.Pnp3607.wins_mem lw ss u.length hh.1 (r * lw + 1) hlt
          have hy := Found.Pnp3607.anyS_mem _ g _ hh.2 W hmem
          rw [hno] at hy
          exact Bool.noConfusion hy

end Found.Pnp3608

#print axioms Found.Pnp3608.phi_big
#print axioms Found.Pnp3608.phi_small
