/-
  T330 piece 3590. found/Pnp3590 -- cell 5 (S5-d): W5L is not computed by ACC0 formulas whose moduli divide Q when NeedW5 Q.
  InAccQ Q L is InAccD (Pnp2329) with the modulus bound replaced by "every modulus m of the formulas has m = 0 or m | Q".
  The proof of w5_not_inAccD (Pnp3519) goes through with this predicate: substitution and the reachability gadgets keep
  it (modP_sub, modP_sgm), the 25 formulas of forms_of_accD (Pnp3493) keep it (forms_of_accQ), they are polynomial
  (forms_polyQ), window 4's comp_of_forms turns them into CompG (AccG Q) circuits (compQ, polyQ), and the power lower
  bound for modulus Q (NeedW5 Q, window 4's need_pow) refutes them (w5_not_inAccQ). With window 4's need_w5_2pow
  (lib/acc/AccW5Need2) this gives: W5L is not computed by ACC0 formulas all of whose moduli divide 2^J (w5_not_2pow).
  This is a stepping stone (prime power moduli); the S5 chain still needs PowLB for composite moduli.
    * InAccQ, modP_sub, modPL_sub, modP_cst, modP_sgm, forms_of_accQ, forms_polyQ, compQ, polyQ, noQ, w5_not_inAccQ, w5_not_2pow.
  CIC dependence: none.
-/
import found.Pnp3519
import lib.acc.AccW5Need2
namespace Found.Pnp3590
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA dpA)
open Found.Pnp821 (encA)
open Found.Pnp191 (asg)
open Found.Pnp3 (PE pe)
open Found.Pnp3490 (cA4 modP4 modPL4 ca_le0)
open Found.Pnp3491 (substA substL cst)
open Found.Pnp3492 (rch)
open Found.Pnp3493 (W5L sgm)

/-- **ACC0 formulas (code-length measure) whose moduli all divide Q.** -/
def InAccQ (Q : Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun e : PE => Exists fun d : Nat => forall n : Nat, Exists fun f : AF =>
    (encA f []).length <= pe e n /\ dpA f <= d /\ modP4 (fun m => m = 0 \/ m ∣ Q) f /\
      forall x : List Bool, x.length = n -> evA (asg x) f = L x

mutual
theorem modP_sub (P : Nat -> Prop) (s : Nat -> AF) (hs : forall i, modP4 P (s i)) :
    forall f : AF, modP4 P f -> modP4 P (substA s f)
  | .var i, _ => hs i
  | .neg f, h => modP_sub P s hs f h
  | .andG l, h => modPL_sub P s hs l h
  | .orG l, h => modPL_sub P s hs l h
  | .modG _ l, h => ⟨h.1, modPL_sub P s hs l h.2⟩
theorem modPL_sub (P : Nat -> Prop) (s : Nat -> AF) (hs : forall i, modP4 P (s i)) :
    forall l : AFL, modPL4 P l -> modPL4 P (substL s l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨modP_sub P s hs f h.1, modPL_sub P s hs l h.2⟩
end

theorem modP_cst (P : Nat -> Prop) : forall b : Bool, modP4 P (cst b)
  | true => True.intro
  | false => True.intro

theorem modP_sgm (P : Nat -> Prop) (n c d i : Nat) : modP4 P (sgm n c d i) := by
  unfold sgm Found.Pnp3493.sg
  cases Nat.decLt i (25 * (n + 2)) with
  | isFalse h => rw [ite_eq_right h]; exact modP_cst P false
  | isTrue h =>
    rw [ite_eq_left h]
    cases Nat.decLt i 25 with
    | isTrue h1 => rw [ite_eq_left h1]; exact modP_cst P _
    | isFalse h1 =>
      rw [ite_eq_right h1]
      cases Nat.decLt i (25 * (n + 1)) with
      | isTrue h2 => rw [ite_eq_left h2]; exact True.intro
      | isFalse h2 => rw [ite_eq_right h2]; exact modP_cst P _

theorem forms_of_accQ (Q : Nat) (hW : InAccQ Q W5L) :
    Exists fun e : PE => Exists fun dd : Nat => forall n : Nat, Exists fun F : Nat -> AF =>
      (forall k, k < 25 -> (encA (F k) []).length <= pe e n /\ dpA (F k) <= dd /\ modP4 (fun m => m = 0 \/ m ∣ Q) (F k)) /\
      forall c d, c < 5 -> d < 5 -> forall x : Nat -> Bool, evA x (F (5 * c + d)) = rch x n c d :=
  match hW with
  | ⟨e, d0, h⟩ => ⟨Found.Pnp3493.EW e, d0 + 1, fun n => match h (25 * (n + 2)) with
    | ⟨f, hl, hd, hm, hv⟩ => ⟨Found.Pnp3493.FW n f, fun k _ => ⟨by
        rw [Found.Pnp3493.pe_EW, ← Found.Pnp3493.e50]
        exact Nat.le_trans (Found.Pnp3491.len_sub _ (Found.Pnp3493.ln_sgm n _ _) f) (Nat.mul_le_mul_left 2 hl),
      Nat.le_trans (Found.Pnp3491.dp_sub _ 1 (Found.Pnp3493.dp_sgm n _ _) f) (Nat.add_le_add_right hd 1),
      modP_sub _ _ (modP_sgm _ n _ _) f hm⟩,
      fun c d hc hd5 x => by
        have hk : Found.Pnp3493.dmB 4 (5 * c + d) = (c, d) := Found.Pnp3493.dm_eq 4 c d (Nat.le_of_lt_succ hd5)
        show evA x (substA (sgm n (Found.Pnp3493.dmB 4 (5 * c + d)).1 (Found.Pnp3493.dmB 4 (5 * c + d)).2) f) = rch x n c d
        rw [hk, Found.Pnp3491.ev_sub]
        show evA (fun i => evA x (sgm n c d i)) f = rch x n c d
        rw [Found.Pnp2287.evA_ext _ _ (fun i => Found.Pnp3493.ev_sgm x n c d i) f,
          hv _ (Found.Pnp2454.len_gen _ _)]
        show (Nat.beq (Found.Pnp3493.dmB 24 (Found.Pnp2454.gen (25 * (n + 2)) (Found.Pnp3492.pre x n c d)).length).2 0 &&
          rch (asg (Found.Pnp2454.gen (25 * (n + 2)) (Found.Pnp3492.pre x n c d))) (Found.Pnp3493.dmB 24 (Found.Pnp2454.gen (25 * (n + 2)) (Found.Pnp3492.pre x n c d)).length).1 0 0) = _
        rw [Found.Pnp2454.len_gen, show Found.Pnp3493.dmB 24 (25 * (n + 2)) = (n + 2, 0) from Found.Pnp3493.dm_eq 24 (n + 2) 0 (Nat.zero_le 24)]
        show rch (asg (Found.Pnp2454.gen (25 * (n + 2)) (Found.Pnp3492.pre x n c d))) (n + 2) 0 0 = rch x n c d
        rw [Found.Pnp3492.rch_loc _ (Found.Pnp3492.pre x n c d) (n + 2) (fun i hi => Found.Pnp2454.asg_gen _ _ i hi) 0 0 (Nat.zero_lt_succ 4)]
        exact Found.Pnp3492.rch_pre x n c d hc hd5⟩⟩

theorem forms_polyQ (Q : Nat) (hW : InAccQ Q W5L) :
    Exists fun C0 : Nat => Exists fun k0 : Nat => Exists fun dd : Nat =>
      1 <= k0 /\ forall n : Nat, 1 <= n -> Exists fun F : Nat -> AF =>
        (forall k, k < 25 -> cA4 (F k) <= C0 * n ^ k0 /\ dpA (F k) <= dd /\ modP4 (fun m => m = 0 \/ m ∣ Q) (F k)) /\
        forall c d, c < 5 -> d < 5 -> forall x : Nat -> Bool, evA x (F (5 * c + d)) = rch x n c d :=
  by
  obtain ⟨e, dd, h⟩ := forms_of_accQ Q hW
  obtain ⟨c, hc⟩ := Found.Pnp2857.pe_poly e
  refine ⟨3 ^ c, c + 1, dd, Nat.le_add_left 1 c, fun n hn => ?_⟩
  obtain ⟨F, hF, hR⟩ := h n
  refine ⟨F, fun k hk => ?_, hR⟩
  obtain ⟨hl, hd, hm⟩ := hF k hk
  exact ⟨Nat.le_trans (ca_le0 (F k)) (Nat.le_trans hl (Nat.le_trans (hc n)
    (Nat.le_trans (Found.Pnp3505.pow_le_left (n + 2) (3 * n) (Found.Pnp3505.two_le3 n hn) c)
      (Nat.le_trans (Nat.le_of_eq (Found.Pnp3505.mul_pow' 3 n c)) (Nat.mul_le_mul_left (3 ^ c) (Found.Pnp3505.pow_le_succ n hn c)))))),
    hd, hm⟩


/-- **formulas whose moduli divide Q give a CompG (AccG Q) circuit.** -/
theorem compQ (P : Nat -> Prop) (Q n dd : Nat) (F : Nat -> AF) (hP : forall m, P m -> m = 0 \/ m ∣ Q) (hn : 0 < n)
    (hd : forall k, k < 25 -> dpA (F k) <= dd) (hm : forall k, k < 25 -> LibAccFmCirc.modP P (F k))
    (hv : forall c d, c < 5 -> d < 5 -> forall x, evA x (F (5 * c + d)) = LibAccW5Reach.rch x n c d) :
    LibAccW5SplitG.CompG (LibAccW5SplitG.AccG Q) n (dd + 2)
      ((dd + 1) * (2 * LibAccDep2Sep.gsum (fun k => LibAccFmSize.cA (F k)) 25) + 25) := by
  have h := LibAccFmCirc.comp_of_forms P Q n dd F hP hn hd hm hv
  refine LibAccW5SplitG.w5_monoG (LibAccW5SplitG.AccG Q) n (dd + 2) _ (dd + 2) _ h (Nat.le_refl _) ?_
  have s := LibAccFmSize.tbF_size F 25 LibAccFmCirc.T0
  rw [LibAccFmSize.tabW_T0, Nat.zero_add] at s
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (dd + 1) (Nat.mul_le_mul_left 2 s)) 25

theorem polyQ (Q C0 k0 dd : Nat)
    (hF : forall n, 1 <= n -> Exists fun F : Nat -> AF =>
      (forall k, k < 25 -> LibAccFmSize.cA (F k) <= C0 * n ^ k0 /\ dpA (F k) <= dd /\
        LibAccFmCirc.modP (fun m => m = 0 \/ m ∣ Q) (F k)) /\
      forall c d, c < 5 -> d < 5 -> forall x, evA x (F (5 * c + d)) = LibAccW5Reach.rch x n c d) :
    LibAccW5Poly.Poly1 (LibAccW5SplitG.CompG (LibAccW5SplitG.AccG Q)) ((dd + 1) * (2 * (25 * C0)) + 25) k0 (dd + 2) :=
  fun n hn =>
  match hF n hn with
  | ⟨F, hb, hv⟩ =>
    LibAccW5SplitG.w5_monoG (LibAccW5SplitG.AccG Q) n (dd + 2) _ (dd + 2) _
      (compQ _ Q n dd F (fun _ h => h) hn (fun k hk => (hb k hk).2.1) (fun k hk => (hb k hk).2.2) hv) (Nat.le_refl _)
      (LibAccW5Poly.wire_le dd C0 _ (n ^ k0) (LibAccW5Poly.gsum_le _ _ 25 (fun k hk => (hb k hk).1))
        (LibAccAmpW5.one_le_pw n hn k0))

theorem noQ (Q : Nat) (hL : LibAccAmpW5.PowLB (LibAccW5SplitG.CompG (LibAccW5SplitG.AccG Q)) 1 0 0) (C0 k0 dd : Nat)
    (hk : 1 <= k0)
    (hF : forall n, 1 <= n -> Exists fun F : Nat -> AF =>
      (forall k, k < 25 -> LibAccFmSize.cA (F k) <= C0 * n ^ k0 /\ dpA (F k) <= dd /\
        LibAccFmCirc.modP (fun m => m = 0 \/ m ∣ Q) (F k)) /\
      forall c d, c < 5 -> d < 5 -> forall x, evA x (F (5 * c + d)) = LibAccW5Reach.rch x n c d) : False :=
  LibAccW5Poly.mag1 (LibAccW5SplitG.CompG (LibAccW5SplitG.AccG Q)) 1 0 0 (LibAccW5SplitG.w5_monoG _)
    (LibAccW5SplitG.w5_splitG _) hL _ k0 (dd + 2) hk (polyQ Q C0 k0 dd hF)

/-- **W5L is not computed by ACC0 formulas whose moduli divide Q, when NeedW5 Q.** -/
theorem w5_not_inAccQ (Q : Nat) (hN : LibAccW5Need.NeedW5 Q) : Not (InAccQ Q W5L) := fun hW =>
  match forms_polyQ Q hW with
  | ⟨C0, k0, dd, hk, hF⟩ =>
    noQ Q (LibAccW5Need.need_pow Q hN) C0 k0 dd hk (fun n hn =>
      match hF n hn with
      | ⟨F, hFk, hev⟩ =>
        ⟨F, fun k hk' =>
          match hFk k hk' with
          | ⟨a, b, c⟩ => ⟨(Found.Pnp3519.cA_eq (F k)) ▸ a, b, Found.Pnp3519.mp_A _ (F k) c⟩,
         fun c d hc hd x => (hev c d hc hd x).trans (Found.Pnp3519.rch_eq x n c d)⟩)

/-- **W5L is not computed by ACC0 formulas whose moduli divide 2^J (J >= 1).** -/
theorem w5_not_2pow (J : Nat) (hJ : 1 <= J) : Not (InAccQ (2 ^ J) W5L) :=
  w5_not_inAccQ (2 ^ J) (LibAccW5Need2.need_w5_2pow J hJ)

end Found.Pnp3590

#print axioms Found.Pnp3590.modP_sub
#print axioms Found.Pnp3590.modPL_sub
#print axioms Found.Pnp3590.modP_cst
#print axioms Found.Pnp3590.modP_sgm
#print axioms Found.Pnp3590.forms_of_accQ
#print axioms Found.Pnp3590.forms_polyQ
#print axioms Found.Pnp3590.compQ
#print axioms Found.Pnp3590.polyQ
#print axioms Found.Pnp3590.noQ
#print axioms Found.Pnp3590.w5_not_inAccQ
#print axioms Found.Pnp3590.w5_not_2pow
