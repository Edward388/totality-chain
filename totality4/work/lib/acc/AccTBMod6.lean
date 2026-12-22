/-
  lib/acc/AccTBMod6.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 204 (wall W34a closed at
  the Tardos–Barrington strength): a MOD_6 gate of degree d (any integer coefficients a on subsets, value
  gv0 a Y d on the true set Y) that vanishes modulo 6 exactly at the empty set of the ground list G has
  |G| < need d (2d+1) 0 ≤ 2d + 1 + 2^(2d+1)·d (tb_mod6, tb_bound). Proof: stack 2d + 1 nonempty blocks on whose
  unions the gate is even (lib/acc/AccTBStack.stack, Chevalley–Warning mod 2); on those unions it is then
  nonzero modulo 3 except at the empty union, and the block projection has cube degree d (CD_proj), so the
  MOD_3 bound nor3_cd allows at most 2d blocks. The tower bound of lib/acc/AccDegDFail becomes 2^{O(d)}.
    un_ne, need_le, tb_mod6, tb_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBStack
import lib.acc.AccBBR

namespace LibAccTBMod6
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccCubeProj LibAccCWSys LibAccTBStack
open LibAccDeg2Ramsey

theorem un_ne (Bf : Nat → List Nat) (j : Nat) (S : List Nat) (h : Bf j ≠ []) : un Bf (j :: S) ≠ [] := by
  show Bf j ++ un Bf S ≠ []
  match e : Bf j with
  | [] => exact absurd e h
  | _ :: _ => exact fun c => nomatch c

theorem need_le (d : Nat) : ∀ k i, need d k i + 2 ^ i * d ≤ k + 2 ^ (i + k) * d
  | 0, i => by show 0 + 2 ^ i * d ≤ 0 + 2 ^ i * d; exact Nat.le_refl _
  | k + 1, i => by
    have ih := need_le d k (i + 1)
    show 2 ^ i * d + 1 + need d k (i + 1) + 2 ^ i * d ≤ k + 1 + 2 ^ (i + (k + 1)) * d
    have e1 : 2 ^ (i + 1) * d = 2 ^ i * d + 2 ^ i * d := by
      show 2 ^ i * 2 * d = 2 ^ i * d + 2 ^ i * d
      generalize 2 ^ i = q; lib_nat
    have e2 : i + 1 + k = i + (k + 1) := Nat.succ_add i k
    rw [e1, e2] at ih
    have e3 : 2 ^ i * d + 1 + need d k (i + 1) + 2 ^ i * d = 1 + (need d k (i + 1) + (2 ^ i * d + 2 ^ i * d)) := by
      generalize 2 ^ i * d = q; generalize need d k (i + 1) = r; lib_nat
    rw [e3, show k + 1 + 2 ^ (i + (k + 1)) * d = 1 + (k + 2 ^ (i + (k + 1)) * d) by
      generalize 2 ^ (i + (k + 1)) * d = q; lib_nat]
    exact Nat.add_le_add_left ih 1

/-- **Tardos–Barrington bound for one MOD_6 gate.** -/
theorem tb_mod6 (a : List Nat → Nat) (d : Nat) (G : List Nat) (H0 : md 6 (gv0 a [] d) = 0)
    (H1 : ∀ Y, Y ∈ pw G → Y ≠ [] → md 6 (gv0 a Y d) ≠ 0) : G.length < need d (d + d + 1) 0 :=
  match Nat.lt_or_ge G.length (need d (d + d + 1) 0) with
  | Or.inl h => h
  | Or.inr hge => by
    let P : List Nat → Nat := fun Y => gv0 a Y d
    have h0 : md 2 (P []) = 0 := by
      show md 2 (gv0 a [] d) = 0
      rw [LibAccBBR.md2_of_md6, H0]; rfl
    obtain ⟨Bf, Pre, V, eG, hT, hne⟩ :=
      stack P G d (CD_gv0 2 G a d) (d + d + 1) 0 (fun _ => []) [] G (inv0 P G h0) hge
    have hPG : SubL Pre G := by rw [eG]; exact subl_app V Pre Pre (subl_nil Pre)
    let N := up 0 (0 + (d + d + 1))
    have hN : SubL (un Bf N) G := subl_trans _ Pre G (hT N (subl_pw N N (subl_nil N))).1 hPG
    have hproj : CD 3 N d (fun S => P (un Bf S)) :=
      CD_proj (by decide) Bf N d P (CD_sub G (un Bf N) d P hN (CD_gv0 3 G a d))
    have H0' : md 3 (P (un Bf [])) = 0 := by
      show md 3 (gv0 a [] d) = 0
      rw [LibAccBBR.md3_of_md6, H0]; rfl
    have H1' : ∀ S, S ∈ pw N → S ≠ [] → md 3 (P (un Bf S)) ≠ 0 := by
      intro S hS hSne z
      have t := hT S hS
      have six := LibAccAndMod6.six _ t.2 z
      have hz6 : md 6 (P (un Bf S)) = 0 := md_zero_of_dvd (by decide) six
      have hmem : un Bf S ∈ pw G := subl_pw G _ (subl_trans _ Pre G t.1 hPG)
      match S, hS, hSne with
      | [], _, hSne => exact hSne rfl
      | j :: S', hS, _ =>
        have hj : j < 0 + (d + d + 1) := by
          have m := mem_up j _ 0 (LibAccRamseyD.mem_of_subl j (j :: S') N (pw_subl N _ hS) (List.Mem.head _))
          exact Nat.lt_of_lt_of_le m.2 (Nat.le_of_eq (Nat.zero_add _))
        exact H1 _ hmem (un_ne Bf j S' (hne j hj)) hz6
    have bound := nor3_cd (fun S => P (un Bf S)) d N hproj H0' H1'
    rw [len_up, Nat.zero_add] at bound
    exact absurd bound (Nat.not_succ_le_self (d + d))

/-- **The explicit 2^{O(d)} form.** -/
theorem tb_bound (a : List Nat → Nat) (d : Nat) (G : List Nat) (H0 : md 6 (gv0 a [] d) = 0)
    (H1 : ∀ Y, Y ∈ pw G → Y ≠ [] → md 6 (gv0 a Y d) ≠ 0) : G.length < d + d + 1 + 2 ^ (d + d + 1) * d := by
  have h := tb_mod6 a d G H0 H1
  have hn := need_le d (d + d + 1) 0
  rw [Nat.zero_add] at hn
  exact Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) hn)

end LibAccTBMod6

#print axioms LibAccTBMod6.un_ne
#print axioms LibAccTBMod6.need_le
#print axioms LibAccTBMod6.tb_mod6
#print axioms LibAccTBMod6.tb_bound
