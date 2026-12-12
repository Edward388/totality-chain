/-
  lang/UnramGal — unramified ℓ-adic levels are Galois (LGL P2d-0, T4, Tr23c-3b).
  For a prime ℓ = j + 2 and h̄ = h0 :: hs ++ [1] over ℤ/ℓ irreducible and separable (A h̄ + C h̄' = 1), with
  H = lift of h̄ to ℤ[y], the Frobenius conjugates a_k = y^(ℓ^k) (k ≤ |hs|) are simple roots of H modulo (ℓ, H);
  Newton's sequences from them are deg H root sequences of H in ℤ_ℓ[y]/(H), pairwise different modulo ℓ:
      ∃ rs, |rs| = deg H,  RootSeq ℓ H H r (r ∈ rs),  DistinctSeq ℓ H r_a r_b (a ≠ b).                 (unram_gal)
  This is the field `galois` of AlgClos.Tower for an unramified level.
    gen, gen_len, gen_get, gen_mem, swap1, le_ex, tri, one_mul', zero_add', rho_l, psi_l, map_lift, fi_zero,
    map_fix, fi_ev, root_fi, unit_fi, a0, pi_a0, pi_H, pi_cstl, h0_k, hu_k, rseq, rseq_root, step1, eqw_pi,
    rseq_one, unram_gal
  Lean 4 core plus lang/RedEval, lang/UnramLayer, lang/KronUniq; proofs by hand (lib_ring), no axioms.
-/
import lang.RedEval
import lang.UnramLayer
import lang.KronUniq

namespace UnramGal

open DetChain
open LibPoly (ev)
open LibInt (intR)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR mulR)
open NumField (ZP degZ)
open ZPRing (T polyR nz)
open PDiv (cst)
open HenselTower (liftP)
open HenselPoly (derivP henselSeq)
open AdjRootZ (iota theta)
open PolQuotZ (qRing)
open FrobHom (fi)

/-! ### lists and natural numbers -/

/-- the list [f k, f (k + 1), …, f (k + n − 1)]. -/
def gen {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | k, n + 1 => f k :: gen f (k + 1) n

theorem gen_len {α : Type} (f : Nat → α) : ∀ n k, (gen f k n).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg Nat.succ (gen_len f n (k + 1))

theorem add_assoc' (a b : Nat) : ∀ c, a + b + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc' a b c)

theorem zero_add' : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add' n)

theorem one_mul' : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (one_mul' n)

theorem succ_add' (m : Nat) : ∀ n : Nat, m + 1 + n = m + n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (succ_add' m n)

theorem swap1 (a : Nat) : ∀ s : Nat, a + 1 + s = s + 1 + a
  | 0 => (FrobOrbit.one_add a).symm
  | s + 1 => (congrArg Nat.succ (swap1 a s)).trans (succ_add' (s + 1) a).symm

theorem le_ex {a b : Nat} (h : a ≤ b) : Exists fun s => b = a + s := by
  induction h with
  | refl => exact Exists.intro 0 rfl
  | step _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact Exists.intro (s + 1) (congrArg Nat.succ hs)

theorem tri : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.succ_pos b)
  | a + 1, 0 => Or.inr (Or.inr (Nat.succ_pos a))
  | a + 1, b + 1 =>
    match tri a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_lt_succ h))

theorem gen_get {α : Type} (f : Nat → α) : ∀ n k a (ha : a < (gen f k n).length),
    (gen f k n).get ⟨a, ha⟩ = f (k + a)
  | 0, _, a, ha => by
    have h0 : a < 0 := by
      rw [gen_len] at ha
      exact ha
    exact (Nat.not_lt_zero a h0).elim
  | _ + 1, _, 0, _ => rfl
  | n + 1, k, a + 1, ha => by
    have ha' : a < (gen f (k + 1) n).length := by
      rw [gen_len]
      rw [gen_len] at ha
      exact Nat.lt_of_succ_lt_succ ha
    have e : k + 1 + a = k + (a + 1) := (add_assoc' k 1 a).trans (congrArg (fun t => k + t) (FrobOrbit.one_add a))
    exact (gen_get f n (k + 1) a ha').trans (congrArg f e)

theorem gen_mem {α : Type} (f : Nat → α) (x : α) : ∀ n k, x ∈ gen f k n → Exists fun i => x = f i
  | 0, _, hm => (IrrProd.nil_false x hm).elim
  | n + 1, k, hm => by
    have hm' : List.Mem x (f k :: gen f (k + 1) n) := hm
    cases hm' with
    | head => exact Exists.intro k rfl
    | tail _ h2 => exact gen_mem f x n (k + 1) h2

/-! ### the Frobenius on 𝔽_ℓ[y]/(h) -/

section
variable (j : Nat)

theorem fi_zero {U : Type} (L : CRing U) : ∀ k, fi L j k L.zero = L.zero
  | 0 => rfl
  | k + 1 => by
    show Frobenius.pw L (fi L j k L.zero) (j + 1 + 1) = L.zero
    rw [fi_zero L k]
    exact FrobHom.pw_zero L (j + 1)

theorem map_fix {U : Type} (L : CRing U) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (φ : RHom (ZMod.ring (j + 1)) L) :
    ∀ l : List (ZMod.Zp (j + 1)), (l.map φ.f).map (fun x => Frobenius.pw L x (j + 1 + 1)) = l.map φ.f
  | [] => rfl
  | c :: l => by
    show Frobenius.pw L (φ.f c) (j + 1 + 1) :: (l.map φ.f).map (fun x => Frobenius.pw L x (j + 1 + 1)) = φ.f c :: l.map φ.f
    rw [map_fix L hpr φ l]
    exact congrArg (fun t => t :: l.map φ.f) (FrobHom.fi_const L j hpr φ c 1)

/-- **the Frobenius iterates commute with evaluating a polynomial over ℤ/ℓ.** -/
theorem fi_ev {U : Type} (L : CRing U) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (φ : RHom (ZMod.ring (j + 1)) L) (l : List (ZMod.Zp (j + 1))) (x : U) :
    ∀ k, fi L j k (ev L (l.map φ.f) x) = ev L (l.map φ.f) (fi L j k x)
  | 0 => rfl
  | k + 1 => by
    show Frobenius.pw L (fi L j k (ev L (l.map φ.f) x)) (j + 1 + 1) = ev L (l.map φ.f) (Frobenius.pw L (fi L j k x) (j + 1 + 1))
    rw [fi_ev L hpr φ l x k]
    have e := KronUniq.ev_map L L (fun y => Frobenius.pw L y (j + 1 + 1))
      (FrobHom.frobH L j hpr (FrobHom.char_of L j φ)).add (FrobHom.frobH L j hpr (FrobHom.char_of L j φ)).mul
      (FrobHom.frobH L j hpr (FrobHom.char_of L j φ)).zero (l.map φ.f) (fi L j k x)
    rw [map_fix j L hpr φ l] at e
    exact e.symm

end

/-! ### the reduction π : ℤ[y] → 𝔽_ℓ[y]/(h̄) -/

section
variable (j : Nat) (h : List (ZMod.Zp (j + 1)))

theorem rho_l : (IntRed.rho (j + 1)).f (Int.ofNat (j + 1 + 1)) = (ZMod.ring (j + 1)).zero := by
  show LibRing.castN (ZMod.ring (j + 1)) (j + 1 + 1) = ZMod.mk (j + 1) 0
  rw [IntCast.castN_mk]
  exact Subtype.ext (ZMod.md_self (j + 1))

theorem psi_l : (RedEval.psi j h).f (Int.ofNat (j + 1 + 1)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := by
  show (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f ((IntRed.rho (j + 1)).f (Int.ofNat (j + 1 + 1))) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
  rw [rho_l]
  exact (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero

theorem map_lift (l : List (ZMod.Zp (j + 1))) :
    (HenselRed.liftL (j + 1) l).map (RedEval.psi j h).f = l.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f := by
  show (HenselRed.liftL (j + 1) l).map (fun a => (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f ((IntRed.rho (j + 1)).f a)) = l.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f
  rw [← SplitField.map_map' (IntRed.rho (j + 1)).f (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f, HenselRed.lift_map]

/-- the Frobenius conjugates of θ are roots of h̄. -/
theorem root_fi (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (k : Nat) : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((h ++ [(ZMod.ring (j + 1)).one]).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero :=
  (fi_ev j (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) hpr (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (h ++ [(ZMod.ring (j + 1)).one]) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) k).symm.trans
    ((congrArg (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k) (AdjRootZ.theta_root (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)).trans (fi_zero j (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) k))

/-- **h̄'(θ_k) is a unit** with inverse C(θ_k). -/
theorem unit_fi (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (A C : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (h ++ [(ZMod.ring (j + 1)).one])) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])))) [(ZMod.ring (j + 1)).one]) (k : Nat) :
    (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one := by
  have e1 : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (h ++ [(ZMod.ring (j + 1)).one])) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])))).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))
      = ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ([(ZMod.ring (j + 1)).one].map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) :=
    RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) _ _ (FactorRoot.map_ext (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) _ _ hsep)
  rw [RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) _ _ (FactorRoot.map_addR (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (mulR (ZMod.ring (j + 1)) A (h ++ [(ZMod.ring (j + 1)).one])) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])))),
    RootScale.ev_addR,
    RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) _ _ (FactorRoot.map_mulR (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (h ++ [(ZMod.ring (j + 1)).one]) A),
    RootScale.ev_ext (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) _ _ (FactorRoot.map_mulR (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])) C),
    RootScale.ev_mulR, RootScale.ev_mulR, root_fi j h hpr k] at e1
  have e2 : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ([(ZMod.ring (j + 1)).one].map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one := by
    show (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f (ZMod.ring (j + 1)).one) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one
    rw [(iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).one]
    lib_ring
  rw [e2] at e1
  have e3 : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (A.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero)
        ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h))) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).f) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)))) := by lib_ring
  rw [e3]
  exact e1

/-- the Frobenius conjugates y^(ℓ^k) in ℤ[y]. -/
def a0 : Nat → T
  | 0 => CycAut.Y
  | k + 1 => Frobenius.pw polyR (a0 k) (j + 1 + 1)

theorem pi_a0 : ∀ k, (RedEval.piH j h).f (a0 j k) = fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)
  | 0 => RedEval.pi_Y j h
  | k + 1 => by
    show (RedEval.piH j h).f (Frobenius.pw polyR (a0 j k) (j + 1 + 1)) = Frobenius.pw (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h)) (j + 1 + 1)
    rw [RedEval.rhom_pw, pi_a0 k]

theorem pi_H : (RedEval.piH j h).f (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := by
  show RedEval.piL j h (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))).1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
  rw [RedEval.piL_nz]
  show ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) ((HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])).map (RedEval.psi j h).f) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
  rw [map_lift]
  exact AdjRootZ.theta_root (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h

theorem pi_cstl : (RedEval.piH j h).f (cst (Int.ofNat (j + 1 + 1))) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := (RedEval.pi_cst j h _).trans (psi_l j h)

/-- **a_k is a root of H modulo (ℓ, H).** -/
theorem h0_k (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (k : Nat) : Exists fun c : T => Exists fun s : T =>
    ev polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) (a0 j k) = polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) c) (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) s) := by
  have hz : RedEval.piL j h (ev polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) (a0 j k)).1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := by
    show (RedEval.piH j h).f (ev polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) (a0 j k)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
    rw [RedEval.pi_ev, pi_a0, map_lift]
    exact root_fi j h hpr k
  obtain ⟨c, s, e⟩ := RedEval.ker_pi j h _ hz
  rw [CycSqf.nz_val] at e
  exact Exists.intro c (Exists.intro s e)

/-- **H'(a_k) C(a_k) ≡ 1 modulo (ℓ, H).** -/
theorem hu_k (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (A C : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (h ++ [(ZMod.ring (j + 1)).one])) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])))) [(ZMod.ring (j + 1)).one]) (k : Nat) :
    Exists fun d : T => Exists fun t : T =>
      polyR.mul (ev polyR (derivP polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])))) (a0 j k)) (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (a0 j k))
        = polyR.add polyR.one (polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) d) (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) t)) := by
  have hz : RedEval.piL j h (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])))) (a0 j k))
      (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (a0 j k))) (polyR.neg polyR.one)).1 = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero := by
    show (RedEval.piH j h).f (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])))) (a0 j k))
      (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (a0 j k))) (polyR.neg polyR.one)) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero
    rw [(RedEval.piH j h).add, (RedEval.piH j h).mul, (RedEval.piH j h).neg, (RedEval.piH j h).one, HenselInt.deriv_lift, RedEval.pi_ev, RedEval.pi_ev, pi_a0,
      ← SepUnit.derivP_map intR (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (RedEval.psi j h), map_lift j h, map_lift j h, SepUnit.derivP_map (ZMod.ring (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h),
      unit_fi j h hpr A C hsep k]
    lib_ring
  obtain ⟨d, t, e⟩ := RedEval.ker_pi j h _ hz
  rw [CycSqf.nz_val] at e
  refine Exists.intro d (Exists.intro t ?_)
  have e2 : polyR.mul (ev polyR (derivP polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])))) (a0 j k)) (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (a0 j k))
      = polyR.add polyR.one (polyR.add (polyR.mul (ev polyR (derivP polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])))) (a0 j k))
        (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (a0 j k))) (polyR.neg polyR.one)) := by lib_ring
  rw [e2, e]

/-- Newton's sequence from a_k. -/
def rseq (C : List (ZMod.Zp (j + 1))) (k : Nat) : Nat → ZP := fun N =>
  (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (a0 j k)) (a0 j k) N).1

theorem rseq_root (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (A C : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (h ++ [(ZMod.ring (j + 1)).one])) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])))) [(ZMod.ring (j + 1)).one]) (k : Nat) :
    AlgClos.RootSeq (j + 1 + 1) (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (rseq j h C k) :=
  match h0_k j h hpr k, hu_k j h hpr A C hsep k with
  | ⟨c0, s0, hc⟩, ⟨d0, t0, hd⟩ => HenselTower.rootSeq_hensel (j + 1 + 1) (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (a0 j k) _ c0 s0 d0 t0 hc hd

/-- one Newton step does not move the class modulo (ℓ, H). -/
theorem step1 (u x c0 s0 d0 t0 : T)
    (hc : ev polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) x = polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) c0) (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) s0))
    (hd : polyR.mul (ev polyR (derivP polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])))) x) u
      = polyR.add polyR.one (polyR.add (polyR.mul (cst (Int.ofNat (j + 1 + 1))) d0) (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) t0))) :
    (RedEval.piH j h).f (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) u x 1) = (RedEval.piH j h).f x := by
  obtain ⟨_, _, ⟨e, f, he⟩⟩ := HenselMod.henselM polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) (cst (Int.ofNat (j + 1 + 1))) u x c0 s0 d0 t0 hc hd 0
  have h1 := congrArg (RedEval.piH j h).f he
  have hl : (RedEval.piH j h).f (polyR.add (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) u x 1) (polyR.neg (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) u x 0)))
      = (RedEval.piH j h).f (polyR.add (polyR.mul (polyR.mul (LibRing.pw polyR (cst (Int.ofNat (j + 1 + 1))) 0) (cst (Int.ofNat (j + 1 + 1)))) e)
        (polyR.mul (nz (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) f)) := h1
  rw [(RedEval.piH j h).add, (RedEval.piH j h).neg, (RedEval.piH j h).add, (RedEval.piH j h).mul, (RedEval.piH j h).mul, (RedEval.piH j h).mul, pi_cstl, pi_H] at hl
  have e3 : (RedEval.piH j h).f (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) u x 1)
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((RedEval.piH j h).f (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) u x 1)) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).neg ((RedEval.piH j h).f (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) u x 0))))
        ((RedEval.piH j h).f (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) u x 0)) := by lib_ring
  rw [e3, hl]
  show (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul ((RedEval.piH j h).f (LibRing.pw polyR (cst (Int.ofNat (j + 1 + 1))) 0)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero) ((RedEval.piH j h).f e))
    ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).mul (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).zero ((RedEval.piH j h).f f))) ((RedEval.piH j h).f x) = (RedEval.piH j h).f x
  lib_ring

/-- **congruence modulo (ℓ, H) is equality after π.** -/
theorem eqw_pi (x y : ZP) (hE : GalRepW.EqW (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one])) (Int.ofNat ((j + 1 + 1) ^ 1)) x y) :
    RedEval.piL j h x = RedEval.piL j h y := by
  obtain ⟨u', hu⟩ := hE
  have e1 : (j + 1 + 1) ^ 1 = (j + 1 + 1) := one_mul' (j + 1 + 1)
  rw [e1] at hu
  obtain ⟨z, hz⟩ := HenselInt.nz_mod _ _ _ hu
  rw [CycAut.nz_add, HenselTower.nz_neg, CycAut.nz_mul] at hz
  have h1 := congrArg (RedEval.piH j h).f hz
  rw [(RedEval.piH j h).add, (RedEval.piH j h).neg, (RedEval.piH j h).add, (RedEval.piH j h).mul, (RedEval.piH j h).mul, pi_H, pi_cstl] at h1
  have hx : (RedEval.piH j h).f (nz x) = RedEval.piL j h x := RedEval.piL_nz j h x
  have hy : (RedEval.piH j h).f (nz y) = RedEval.piL j h y := RedEval.piL_nz j h y
  rw [hx, hy] at h1
  have e2 : RedEval.piL j h x = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).add (RedEval.piL j h x) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h).neg (RedEval.piL j h y))) (RedEval.piL j h y) := by
    lib_ring
  rw [e2, h1]
  lib_ring

theorem rseq_one (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (A C : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (h ++ [(ZMod.ring (j + 1)).one])) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) (h ++ [(ZMod.ring (j + 1)).one])))) [(ZMod.ring (j + 1)).one]) (k : Nat) :
    RedEval.piL j h (rseq j h C k 1) = fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) := by
  show (RedEval.piH j h).f (henselSeq polyR (liftP (HenselRed.liftL (j + 1) (h ++ [(ZMod.ring (j + 1)).one]))) (ev polyR (liftP (HenselRed.liftL (j + 1) C)) (a0 j k)) (a0 j k) 1) = _
  obtain ⟨c0, s0, hc⟩ := h0_k j h hpr k
  obtain ⟨d0, t0, hd⟩ := hu_k j h hpr A C hsep k
  rw [step1 j h _ _ c0 s0 d0 t0 hc hd, pi_a0]

end

/-! ### the Galois property -/

/-- **an unramified level is Galois**: deg H distinct root sequences of H in ℤ_ℓ[y]/(H). -/
theorem unram_gal (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1)) (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (Found.Mot60.polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (Found.Mot60.mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (A C : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))) [(ZMod.ring (j + 1)).one]) :
    Exists fun rs : List (Nat → ZP) => rs.length = degZ (HenselRed.liftL (j + 1) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])) ∧
      (∀ r, r ∈ rs → AlgClos.RootSeq (j + 1 + 1) (HenselRed.liftL (j + 1) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])) (HenselRed.liftL (j + 1) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])) r) ∧
      ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
        AlgClos.DistinctSeq (j + 1 + 1) (HenselRed.liftL (j + 1) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩) := by
  refine Exists.intro (gen (rseq j (h0 :: hs) C) 0 (hs.length + 1)) (And.intro ?_ (And.intro ?_ ?_))
  · rw [gen_len]
    exact (GaussIrr.zp_monic _ _ (UnramLayer.monic_lift j _ _ (SepIrr.monicG (ZMod.ring (j + 1)) h0 hs))).2.symm
  · intro r hr
    obtain ⟨i, hi⟩ := gen_mem _ r _ _ hr
    rw [hi]
    exact rseq_root j (h0 :: hs) hpr A C hsep i
  · intro a b ha hb hab
    have hlen : (gen (rseq j (h0 :: hs) C) 0 (hs.length + 1)).length = hs.length + 1 := gen_len _ _ _
    have ha2 : a < hs.length + 1 := by
      rw [hlen] at ha
      exact ha
    have hb2 : b < hs.length + 1 := by
      rw [hlen] at hb
      exact hb
    rw [gen_get, gen_get, zero_add', zero_add']
    refine Exists.intro 1 (fun hE => ?_)
    have hpi := eqw_pi j (h0 :: hs) _ _ hE
    rw [rseq_one j (h0 :: hs) hpr A C hsep a, rseq_one j (h0 :: hs) hpr A C hsep b] at hpi
    cases tri a b with
    | inl hlt =>
      obtain ⟨s, hsb⟩ := @le_ex (a + 1) b hlt
      have hd : s + 1 + a ≤ hs.length := by
        rw [← swap1 a s, ← hsb]
        exact Nat.le_of_lt_succ hb2
      rw [hsb, swap1 a s] at hpi
      exact FrobOrbit.orbit_q j hpr h0 hs hirr a s hd hpi
    | inr hor =>
      cases hor with
      | inl heq => exact hab heq
      | inr hgt =>
        obtain ⟨s, hsa⟩ := @le_ex (b + 1) a hgt
        have hd : s + 1 + b ≤ hs.length := by
          rw [← swap1 b s, ← hsa]
          exact Nat.le_of_lt_succ ha2
        rw [hsa, swap1 b s] at hpi
        exact FrobOrbit.orbit_q j hpr h0 hs hirr b s hd hpi.symm

end UnramGal

#print axioms UnramGal.gen
#print axioms UnramGal.gen_len
#print axioms UnramGal.add_assoc'
#print axioms UnramGal.zero_add'
#print axioms UnramGal.one_mul'
#print axioms UnramGal.succ_add'
#print axioms UnramGal.swap1
#print axioms UnramGal.le_ex
#print axioms UnramGal.tri
#print axioms UnramGal.gen_get
#print axioms UnramGal.gen_mem
#print axioms UnramGal.fi_zero
#print axioms UnramGal.map_fix
#print axioms UnramGal.fi_ev
#print axioms UnramGal.rho_l
#print axioms UnramGal.psi_l
#print axioms UnramGal.map_lift
#print axioms UnramGal.root_fi
#print axioms UnramGal.unit_fi
#print axioms UnramGal.a0
#print axioms UnramGal.pi_a0
#print axioms UnramGal.pi_H
#print axioms UnramGal.pi_cstl
#print axioms UnramGal.h0_k
#print axioms UnramGal.hu_k
#print axioms UnramGal.rseq
#print axioms UnramGal.rseq_root
#print axioms UnramGal.step1
#print axioms UnramGal.eqw_pi
#print axioms UnramGal.rseq_one
#print axioms UnramGal.unram_gal
