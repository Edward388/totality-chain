/-
  lib/acc/AccTBMod12.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 212 (walls W34a/W34b
  for MOD_12 gates): an AND of k functions of cube degree d (every modulus) that are ≡ 0 (mod 12) at the empty
  input, while on every nonempty input of G some function is ≢ 0 (mod 12), forces
  |G| < need (2k·2d) (k·2d + 1) 0 = 2^{O(dk)} (tb_and12). Each "P ≡ 0 mod 4" is two parity conditions of degree
  ≤ 2d (lib/acc/AccCDHalf), so the blocks come from lib/acc/AccTBMulti.stackK on 2k functions; the MOD_3 bound
  is lib/acc/AccTBMulti.nor3_multi. degd_tb12 is the gate form: k MOD_12 gates of degree d accepting the empty
  input accept a common nonempty F ⊆ [0, n) for n ≥ need (4kd) (2kd + 1) 0 (finite search, no excluded middle).
    hf, dbl, len_dbl, mem_dbl, dbl_mem, md4_of, md3_of, twelve, tb_and12, degd_tb12
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCDHalf
import lib.acc.AccTB2p

namespace LibAccTBMod12
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg LibAccCubeProj LibAccCWSys
open LibAccTBStack LibAccTBMulti LibAccNor3 LibAccRamseyD LibAccDeg2Ramsey LibAccCDHalf LibAccTBFail LibAccTB2p

/-- the second parity function of "≡ 0 mod 4". -/
def hf (P : List Nat → Nat) : List Nat → Nat := fun Y => dv 2 (P Y * P Y + 3 * P Y)

def dbl : List (List Nat → Nat) → List (List Nat → Nat)
  | [] => []
  | P :: Ps => P :: hf P :: dbl Ps

theorem len_dbl : ∀ Ps : List (List Nat → Nat), (dbl Ps).length = 2 * Ps.length
  | [] => rfl
  | _ :: Ps => by
    show (dbl Ps).length + 1 + 1 = 2 * (Ps.length + 1)
    rw [len_dbl Ps]; generalize Ps.length = n; lib_nat

theorem mem_dbl : ∀ (Ps : List (List Nat → Nat)) (Q : List Nat → Nat), Q ∈ dbl Ps →
    ∃ P, P ∈ Ps ∧ (Q = P ∨ Q = hf P)
  | [], _, h => nomatch h
  | P :: _, _, List.Mem.head _ => ⟨P, List.Mem.head _, Or.inl rfl⟩
  | P :: _, _, List.Mem.tail _ (List.Mem.head _) => ⟨P, List.Mem.head _, Or.inr rfl⟩
  | _ :: Ps, Q, List.Mem.tail _ (List.Mem.tail _ h) =>
    match mem_dbl Ps Q h with
    | ⟨P', h1, h2⟩ => ⟨P', List.Mem.tail _ h1, h2⟩

theorem dbl_mem : ∀ (Ps : List (List Nat → Nat)) (P : List Nat → Nat), P ∈ Ps → P ∈ dbl Ps ∧ hf P ∈ dbl Ps
  | [], _, h => nomatch h
  | _ :: _, _, List.Mem.head _ => ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
  | _ :: Ps, P, List.Mem.tail _ h =>
    match dbl_mem Ps P h with
    | ⟨a, b⟩ => ⟨List.Mem.tail _ (List.Mem.tail _ a), List.Mem.tail _ (List.Mem.tail _ b)⟩

theorem md4_of (x : Nat) : md 4 x = md 4 (md 12 x) := by
  have e : 12 * dv 12 x + md 12 x = md 12 x + 4 * (3 * dv 12 x) := by
    generalize dv 12 x = q; generalize md 12 x = r; lib_nat
  exact (congrArg (md 4) ((spec 12 x).trans e)).trans (md_add_mul (by decide : 0 < 4) _ _)

theorem md3_of (x : Nat) : md 3 x = md 3 (md 12 x) := by
  have e : 12 * dv 12 x + md 12 x = md 12 x + 3 * (4 * dv 12 x) := by
    generalize dv 12 x = q; generalize md 12 x = r; lib_nat
  exact (congrArg (md 3) ((spec 12 x).trans e)).trans (md_add_mul (by decide : 0 < 3) _ _)

theorem twelve (c : Nat) (h4 : md 4 c = 0) (h3 : md 3 c = 0) : md 12 c = 0 := by
  have sc := spec 4 c
  rw [h4] at sc
  generalize dv 4 c = b at sc
  subst sc
  have e : 4 * b + 0 = b + 3 * b := by lib_nat
  rw [e, md_add_mul (by decide : 0 < 3)] at h3
  have sb := spec 3 b
  rw [h3] at sb
  generalize dv 3 b = z at sb
  subst sb
  exact (md_unique (by decide : 0 < 12) (show 4 * (3 * z + 0) + 0 = 12 * z + 0 by lib_nat)).1

/-- **Tardos–Barrington bound for an AND of k MOD_12 conditions.** -/
theorem tb_and12 (Ps : List (List Nat → Nat)) (d : Nat) (G : List Nat) (hCD : ∀ P, P ∈ Ps → ∀ m, CD m G d P)
    (H0 : ∀ P, P ∈ Ps → md 12 (P []) = 0) (H1 : ∀ Y, Y ∈ pw G → Y ≠ [] → ∃ P, P ∈ Ps ∧ md 12 (P Y) ≠ 0) :
    G.length < need ((dbl Ps).length * (d + d)) (Ps.length * (d + d) + 1) 0 :=
  match Nat.lt_or_ge G.length (need ((dbl Ps).length * (d + d)) (Ps.length * (d + d) + 1) 0) with
  | Or.inl h => h
  | Or.inr hge => by
    have hG2 : ∀ Q, Q ∈ dbl Ps → CD 2 G (d + d) Q := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_dbl Ps Q hQ
      match e with
      | Or.inl e => rw [e]; exact CD_up (by decide) G d P (hCD P hP 2) d
      | Or.inr e => rw [e]; exact CD_h2 G d P (hCD P hP 4)
    have h4 : ∀ P, P ∈ Ps → md 4 (P []) = 0 := fun P hP => by rw [md4_of, H0 P hP]; rfl
    have h02 : ∀ Q, Q ∈ dbl Ps → md 2 (Q []) = 0 := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_dbl Ps Q hQ
      match e with
      | Or.inl e => rw [e]; exact (of_z4 _ (h4 P hP)).1
      | Or.inr e => rw [e]; exact (of_z4 _ (h4 P hP)).2
    obtain ⟨Bf, Pre, V, eG, hT, hne⟩ :=
      stackK (dbl Ps) G (d + d) hG2 _ 0 (fun _ => []) [] G (inv0K (dbl Ps) G h02) hge
    have hPG : SubL Pre G := by rw [eG]; exact subl_app V Pre Pre (subl_nil Pre)
    let N := up 0 (0 + (Ps.length * (d + d) + 1))
    have hN : SubL (un Bf N) G := subl_trans _ Pre G (hT N (subl_pw N N (subl_nil N))).1 hPG
    have hproj : ∀ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) → CD 3 N d Q := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; exact CD_proj (by decide) Bf N d P (CD_sub G (un Bf N) d P hN (hCD P hP 3))
    have H0' : ∀ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) → md 3 (Q []) = 0 := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; show md 3 (P []) = 0
      rw [md3_of, H0 P hP]; rfl
    have H1' : ∀ S, S ∈ pw N → S ≠ [] → ∃ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) ∧ md 3 (Q S) ≠ 0 := by
      intro S hS hSne
      have t := hT S hS
      have hmem : un Bf S ∈ pw G := subl_pw G _ (subl_trans _ Pre G t.1 hPG)
      match S, hS, hSne with
      | [], _, hSne => exact absurd rfl hSne
      | j :: S', hS, _ =>
        have hj : j < 0 + (Ps.length * (d + d) + 1) := by
          have m := mem_up j _ 0 (mem_of_subl j (j :: S') N (pw_subl N _ hS) (List.Mem.head _))
          exact Nat.lt_of_lt_of_le m.2 (Nat.le_of_eq (Nat.zero_add _))
        obtain ⟨P, hP, h12⟩ := H1 _ hmem (LibAccTBMod6.un_ne Bf j S' (hne j hj))
        have hb := dbl_mem Ps P hP
        have z4 : md 4 (P (un Bf (j :: S'))) = 0 := z4_of _ (t.2 P hb.1) (t.2 (hf P) hb.2)
        exact ⟨fun S => P (un Bf S), mem_mapG' _ Ps P hP, fun z => h12 (twelve _ z4 z)⟩
    have bound := nor3_multi _ d N hproj H0' H1'
    rw [len_up, Nat.zero_add, len_mapG] at bound
    exact absurd bound (Nat.not_succ_le_self _)

/-- **k MOD_12 gates of degree d accepting the empty input accept a common nonempty F ⊆ [0, n).** -/
theorem degd_tb12 (k d n : Nat) (a : Nat → List Nat → Nat) (h0 : ∀ j, j < k → md 12 (gv0 (a j) [] d) = 0)
    (hn : need (2 * k * (d + d)) (k * (d + d) + 1) 0 ≤ n) :
    ∃ F, F ∈ pw (up 0 n) ∧ F ≠ [] ∧ ∀ j, j < k → md 12 (gv0 (a j) F d) = 0 := by
  match e : srch (fun F => nz' F && okM 12 a d k F) (pw (up 0 n)) with
  | some F =>
    obtain ⟨hm, hp'⟩ := srch_some _ F _ e
    match F, hm, hp' with
    | [], _, hp' => exact Bool.noConfusion hp'
    | f :: F', hm, hp' =>
      have hok : okM 12 a d k (f :: F') = true := hp'
      exact ⟨f :: F', hm, List.cons_ne_nil f F', okM_true 12 a d (f :: F') k hok⟩
  | none =>
    have hall := srch_none _ _ e
    have H1 : ∀ Y, Y ∈ pw (up 0 n) → Y ≠ [] → ∃ P, P ∈ gl a d k ∧ md 12 (P Y) ≠ 0 := by
      intro Y hY hne
      match Y, hY, hne with
      | [], _, hne => exact absurd rfl hne
      | y :: Y', hY, _ =>
        have hf' : okM 12 a d k (y :: Y') = false := hall (y :: Y') hY
        obtain ⟨j, hj, hz⟩ := okM_false 12 a d (y :: Y') k hf'
        exact ⟨_, gl_mem a d k j hj, hz⟩
    have hCD : ∀ P, P ∈ gl a d k → ∀ m, CD m (up 0 n) d P := by
      intro P hP m
      obtain ⟨j, _, eP⟩ := mem_gl a d k P hP
      rw [eP]; exact CD_gv0 m (up 0 n) (a j) d
    have H0 : ∀ P, P ∈ gl a d k → md 12 (P []) = 0 := by
      intro P hP
      obtain ⟨j, hj, eP⟩ := mem_gl a d k P hP
      rw [eP]; exact h0 j hj
    have hb := tb_and12 (gl a d k) d (up 0 n) hCD H0 H1
    rw [len_dbl, len_gl, len_up] at hb
    exact absurd (Nat.lt_of_lt_of_le hb hn) (Nat.lt_irrefl n)

end LibAccTBMod12

#print axioms LibAccTBMod12.len_dbl
#print axioms LibAccTBMod12.mem_dbl
#print axioms LibAccTBMod12.dbl_mem
#print axioms LibAccTBMod12.md4_of
#print axioms LibAccTBMod12.md3_of
#print axioms LibAccTBMod12.twelve
#print axioms LibAccTBMod12.tb_and12
#print axioms LibAccTBMod12.degd_tb12
