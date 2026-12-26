/-
  lib/acc/AccSig3NoLocal.lean — T46 shared library, P vs NP cell 5' (round 47a, wall W5 for Sig3Lang): Sig3Lang has
  no local formula of small fan-in. A projection ρ (each target bit a constant or an input bit) turns a gate (S, Q) into
  the gate (variables of ρ on S, Q after refilling the constants) with no more variables (compG, ev_compGs); composing
  a local formula for Sig3Lang with the co-ED template of AccSig3Bin gives a local formula for co-ED, so
      w·K·(K + 1) ≤ ℓ·(ℓ·t) + K + 1        (sig3_no_local)
  for every AND of t gates of fan-in ℓ (one oracle per gate) deciding Sig3Lang on the template's length. At
  t ≈ m^{1+o(1)} this forces ℓ ≥ m^{1/2−o(1)}: Sig3Lang is not locally magnifiable at fan-in m^{o(1)}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLocGen
import lib.acc.AccSig3Bin

namespace LibAccSig3NoLocal
open Found.Pnp815 LibAccNechAF LibAccNechCount LibAccNechED LibAccNechProj LibAccCoEdCnf LibAccBinCnf LibAccSatLb
  LibAccSig3Bin LibAccLocGen

def varsS : Bool ⊕ Nat → List Nat → List Nat
  | .inl _, l => l
  | .inr p, l => p :: l

def varsR (ρ : Nat → Bool ⊕ Nat) : List Nat → List Nat
  | [] => []
  | j :: S => varsS (ρ j) (varsR ρ S)

def rebS (rec : List Bool → List Bool) : Bool ⊕ Nat → List Bool → List Bool
  | .inl b, bs => b :: rec bs
  | .inr _, [] => false :: rec []
  | .inr _, c :: bs => c :: rec bs

def rebuild (ρ : Nat → Bool ⊕ Nat) : List Nat → List Bool → List Bool
  | [], _ => []
  | j :: S, bs => rebS (rebuild ρ S) (ρ j) bs

theorem rebuild_vm (ρ : Nat → Bool ⊕ Nat) (x : Nat → Bool) : ∀ S,
    rebuild ρ S (vmap x (varsR ρ S)) = vmap (fun j => fillB x (ρ j)) S
  | [] => rfl
  | j :: S => by
    show rebS (rebuild ρ S) (ρ j) (vmap x (varsS (ρ j) (varsR ρ S))) = fillB x (ρ j) :: vmap (fun j => fillB x (ρ j)) S
    have ih := rebuild_vm ρ x S
    generalize ρ j = s
    cases s with
    | inl b => show b :: rebuild ρ S (vmap x (varsR ρ S)) = b :: _; rw [ih]
    | inr p => show x p :: rebuild ρ S (vmap x (varsR ρ S)) = x p :: _; rw [ih]

theorem len_varsR (ρ : Nat → Bool ⊕ Nat) : ∀ S, (varsR ρ S).length ≤ S.length
  | [] => Nat.le_refl 0
  | j :: S => by
    show (varsS (ρ j) (varsR ρ S)).length ≤ S.length + 1
    have ih := len_varsR ρ S
    generalize ρ j = s
    cases s with
    | inl _ => exact Nat.le_succ_of_le ih
    | inr _ => exact Nat.succ_le_succ ih

def compG (ρ : Nat → Bool ⊕ Nat) (g : Gate) : Gate := (varsR ρ g.1, fun bs => g.2 (rebuild ρ g.1 bs))

def compGs (ρ : Nat → Bool ⊕ Nat) : List Gate → List Gate
  | [] => []
  | g :: Gs => compG ρ g :: compGs ρ Gs

theorem ev_compGs (ρ : Nat → Bool ⊕ Nat) (x : Nat → Bool) : ∀ Gs,
    evGs x (compGs ρ Gs) = evGs (fun j => fillB x (ρ j)) Gs
  | [] => rfl
  | g :: Gs => by
    show (g.2 (rebuild ρ g.1 (vmap x (varsR ρ g.1))) && evGs x (compGs ρ Gs)) = (g.2 (vmap _ g.1) && evGs _ Gs)
    rw [rebuild_vm, ev_compGs ρ x Gs]

theorem fan_compGs (ρ : Nat → Bool ⊕ Nat) (ℓ : Nat) : ∀ Gs, FanLe ℓ Gs → FanLe ℓ (compGs ρ Gs)
  | [], _ => trivial
  | g :: Gs, h => ⟨Nat.le_trans (len_varsR ρ g.1) h.1, fan_compGs ρ ℓ Gs h.2⟩

theorem len_compGs (ρ : Nat → Bool ⊕ Nat) : ∀ Gs, (compGs ρ Gs).length = Gs.length
  | [] => rfl
  | _ :: Gs => congrArg (· + 1) (len_compGs ρ Gs)

/-- the co-ED template read through Sig3Lang. -/
theorem tmpl_coed (K w u W : Nat) (hw : 0 < w) (hW : (K + 1) * (w + u) + 7 ≤ 2 ^ W) (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true)) (x : Nat → Bool) :
    L (rdF (fun j => fillB x (getT (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))) j))
      (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))).length) = !edB K (w + u) x := by
  have hr : 0 < w + u := Nat.lt_of_lt_of_le hw (Nat.le_add_right w u)
  have e1 := rdF_congr (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))).length (fun j => fillB x (getT (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))) j))
    (fun i => evA x (tbit (getT (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))) i)))
    (fun j _ => (ev_tbit x _).symm)
  show L (rdF _ _) = _
  rw [e1, rd_tmpl, ← encS_fill]
  cases he : edB K (w + u) x with
  | false =>
    rw [(hL _).2 ⟨W, _, wf_inst K (w + u) W hr hW x, rfl, (sat_sig3 _).2 (co_ed_complete K (w + u) x he)⟩]; rfl
  | true =>
    cases hl : L (encSig3 W (shiftF (phi K (w + u) ++ unitX x ((K + 1) * (w + u))))) with
    | false => rfl
    | true =>
      match (hL _).1 hl with
      | ⟨W', f', hwf, he', ht⟩ =>
        have hi := enc_inj W W' _ f' (wf_inst K (w + u) W hr hW x) hwf he'
        rw [← hi.2] at ht
        match (sat_sig3 _).1 ht with
        | ⟨α, hα⟩ => rw [co_ed_sound K (w + u) x α hα] at he; exact Bool.noConfusion he

/-- **Sig3Lang has no local formula of small fan-in.** -/
theorem sig3_no_local (K w u W ℓ : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u)
    (hW : (K + 1) * (w + u) + 7 ≤ 2 ^ W) (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true)) (Gs : List Gate) (hf : FanLe ℓ Gs)
    (hG : ∀ y, evGs y Gs = L (rdF y (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))).length)) :
    w * K * (K + 1) ≤ ℓ * (ℓ * Gs.length) + (K + 1) := by
  have h := coed_no_local_gen K w u ℓ hw hu
    (compGs (getT (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u))))) Gs)
    (fan_compGs _ ℓ Gs hf) (fun x => by rw [ev_compGs, hG, tmpl_coed K w u W hw hW L hL x])
  rw [len_compGs] at h
  exact h

end LibAccSig3NoLocal

#print axioms LibAccSig3NoLocal.rebuild_vm
#print axioms LibAccSig3NoLocal.len_varsR
#print axioms LibAccSig3NoLocal.ev_compGs
#print axioms LibAccSig3NoLocal.fan_compGs
#print axioms LibAccSig3NoLocal.len_compGs
#print axioms LibAccSig3NoLocal.tmpl_coed
#print axioms LibAccSig3NoLocal.sig3_no_local
