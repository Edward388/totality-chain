/-
  lang/SCBHstr — SC_MAP step S11-B5y: B(X) from the Lefschetz package over a commutative ring with explicit
  inverses of the positive integers. The pieces of lang/SCBEigV.lefB_of_eigV are supplied as follows, for degree
  i ≤ d with d = i + k:
      T = i + 1,  w_t(v) = L^t p_t  for the short Lefschetz decomposition v = Σ L^t p_t (SCBShort.lef_dec_short),
      μ_t = 2t(t + k + 1) + k  (SCBMuInv.str_mu, SCBMuHi.str_mu_hi; also on L^(t+k) p_t),
      d_(t,t') = invC  (SCBCasEig.invC_spec),  c_t = prodSh (k + 2t) t k,  u_t = prodShInv  (SCBInvFun),
      Λ^k L^k (L^t p_t) = c_t L^t p_t  (SCBLamShift.lam_shift with the weight of SCBStrEig.elem).
  Indices t beyond the length of the decomposition give zero pieces (pt_ge, itR_zero, lamPow_zero), and the length is
  at most i + 1 (short_len), so the sum pads to T (sumV_pad).
    short_len, kt_le, pt_ge, pt_cases, itR_zero, lamPow_zero, itR_ext, lpow_sumV, sumV_pad, lefB_lef
  Lean 4 core plus lang/SCBEigV, lang/SCBInvFun, lang/SCBMuHi; proofs by hand, no axioms.
-/
import lang.SCBEigV
import lang.SCBInvFun
import lang.SCBMuHi
import lib.RingTac
import lib.Semi

namespace SCBHstr

open DetChain LibRing LibSum SCBDef SCBInv SCBLag SCBStringR SCBLefDecR SCBPrimKillR SCBHornerR SCBCasStr
open SCBStrEig SCBMuInv SCBMuHi SCBShort SCBLamShift SCBInvFun SCBEigV
open SCBEig (ofN)
open SCBCasEig (muC invC invC_spec)

/-- **a short list of weight m has length at most m + 1.** -/
theorem short_len {α : Type} : ∀ (ps : List α) m, Short m ps → ps.length ≤ m + 1
  | [], _, _ => Nat.zero_le _
  | _ :: rest, m, hs => by
    cases hs with
    | inl h0 =>
      rw [h0]
      exact Nat.succ_le_succ (Nat.zero_le m)
    | inr h =>
      obtain ⟨m', hm, hs'⟩ := h
      have ih := short_len rest m' hs'
      rw [← hm]
      exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_succ _))

theorem kt_le (k t : Nat) : t + k ≤ kt k t := by
  rw [kt_eq t k]
  have e : k + 2 * t = (t + k) + t := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

section
variable {R : Type} (K : CRing R)

theorem pt_ge : ∀ (ps : List (Nat → R)) t, ps.length ≤ t → ∀ j, pt K ps t j = K.zero
  | [], _, _, _ => rfl
  | _ :: _, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ :: ps, t + 1, h, j => pt_ge ps t (Nat.le_of_succ_le_succ h) j

theorem pt_cases : ∀ (ps : List (Nat → R)) t, t < ps.length ∨ ∀ j, pt K ps t j = K.zero
  | [], _ => Or.inr (fun _ => rfl)
  | _ :: _, 0 => Or.inl (Nat.zero_lt_succ _)
  | _ :: ps, t + 1 =>
    match pt_cases ps t with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr h => Or.inr h

theorem itR_zero (L : (Nat → R) → Nat → R) (hL : Lin1 K L) :
    ∀ r (u : Nat → R), (∀ j, u j = K.zero) → ∀ i, itR L r u i = K.zero
  | 0, _, h, i => h i
  | r + 1, u, h, i => zero_map K L hL (itR L r u) (itR_zero L hL r u h) i

theorem lamPow_zero (G : (Nat → R) → Nat → R) (hG : Lin1 K G) :
    ∀ s (u : Nat → R), (∀ j, u j = K.zero) → ∀ i, lamPow G s u i = K.zero
  | 0, _, h, i => h i
  | s + 1, u, h, i => zero_map K G hG (lamPow G s u) (lamPow_zero G hG s u h) i

theorem itR_ext (L : (Nat → R) → Nat → R) (hL : Lin1 K L) :
    ∀ r (v w : Nat → R), (∀ j, v j = w j) → ∀ i, itR L r v i = itR L r w i
  | 0, _, _, h => h
  | r + 1, v, w, h => hL.2.2 _ _ (itR_ext L hL r v w h)

/-- **L^s commutes with finite sums.** -/
theorem lpow_sumV (C : CorrData R) (hL : Lin1 K C.L) :
    ∀ s (w : Nat → Nat → R) n j, Lpow C s (sumV K w n) j = sumV K (fun t => Lpow C s (w t)) n j
  | 0, _, _, _ => rfl
  | s + 1, w, n, j => (hL.2.2 _ _ (lpow_sumV C hL s w n) j).trans (L_sumV K C.L hL (fun t => Lpow C s (w t)) n j)

theorem sumV_pad (w : Nat → Nat → R) (n : Nat) (hz : ∀ t, n ≤ t → ∀ j, w t j = K.zero) :
    ∀ a j, sumV K w (n + a) j = sumV K w n j
  | 0, _ => rfl
  | a + 1, j => by
    show K.add (sumV K w (n + a) j) (w (n + a) j) = sumV K w n j
    rw [sumV_pad w n hz a j, hz (n + a) (Nat.le_add_right n a) j]
    lib_ring

/-- **B(X) from the Lefschetz package: weights, sl2 commutator, surjectivity and injectivity of L^k, explicit
inverses of the positive integers, and X = Λ L + L Λ algebraic.** -/
theorem lefB_lef (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hLA : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (hXa : AlgOp (toSemi K) C (casX K C.L G)) (hX : Lin1 K (casX K C.L G))
    (wt : Nat → Nat) (hbd : ∀ j, wt j ≤ C.d + C.d) (hL : Lin1 K C.L) (hΛ : Lin1 K G)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (C.L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (G v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (C.L (G v) i) (K.neg (G (C.L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K C.d))) (v i))
    (surj : ∀ m k, m + k = C.d → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR C.L k u i = y i)
    (inj : ∀ m k, m + k = C.d → ∀ v : Nat → R, HomR K wt m v → (∀ i, itR C.L k v i = K.zero) → ∀ i, v i = K.zero)
    (hΛ0 : ∀ v : Nat → R, HomR K wt 0 v → ∀ i, G v i = K.zero)
    (hΛ1 : ∀ v : Nat → R, HomR K wt 1 v → ∀ i, G v i = K.zero)
    (hDeg : ∀ i v, C.Deg i v → HomR K wt i v)
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    LefB (toSemi K) C := by
  apply lefB_of_eigV K C hC hS hD hLA G hG (casX K C.L G) hXa hX
  intro i hi
  obtain ⟨k, hk⟩ := le_split hi
  have hN : i + k = C.d := hk.symm
  have hdk : C.d - i = k := by
    rw [hk]
    exact add_sub_l i k
  rw [hdk]
  refine ⟨i + 1, muC K k, invC K inv k, fun t => prodSh K (kt k t) t k, fun t => prodShInv K inv (kt k t) t k,
    fun t t' hne => invC_spec K inv hinv k t t' hne,
    fun t _ => prodShInv_spec K inv hinv (kt k t) t k (kt_le k t), fun v hdv => ?_⟩
  obtain ⟨ps, hg, hsh, hsum⟩ := lef_dec_short K wt C.d hbd C.L hL hLw surj (i + 1) i k (Nat.lt_succ_self i) hN v
    (hDeg i v hdv)
  have hkg := good_killR K wt C.d C.L G hL hΛ hLw hΛw hc inj hΛ0 hΛ1 ps i k hN hg
  have e1 : ∀ t j, Lpow C k (itR C.L t (pt K ps t)) j = itR C.L (t + k) (pt K ps t) j := fun t j =>
    (lpow_eq K C hL k _ j).trans (it_add K C.L hL (pt K ps t) t k j)
  have hcomm : ∀ t, t + k = k + t := fun t => by lib_nat
  have e2 : ∀ t j, Lpow C k (itR C.L t (pt K ps t)) j = itR C.L (k + t) (pt K ps t) j := fun t j =>
    (e1 t j).trans (congrArg (fun n => itR C.L n (pt K ps t) j) (hcomm t))
  refine ⟨fun t => itR C.L t (pt K ps t), fun t j => ?_, fun j => ?_, fun t j => ?_, fun j => ?_, fun t _ j _ => ?_⟩
  · show casX K C.L G (itR C.L t (pt K ps t)) j = K.mul (muC K k t) (itR C.L t (pt K ps t) j)
    cases pt_cases K ps t with
    | inl h => exact str_mu K wt C.d C.L G hL hΛ hLw hc ps i k hN hg hkg t (short_le ps i t hsh h) j
    | inr h =>
      have z := itR_zero K C.L hL t _ h
      rw [zero_map K (casX K C.L G) hX _ z j, z j]
      lib_ring
  · have hz : ∀ t, ps.length ≤ t → ∀ j, itR C.L t (pt K ps t) j = K.zero := fun t ht j =>
      itR_zero K C.L hL t _ (pt_ge K ps t ht) j
    obtain ⟨a, ha⟩ := le_split (short_len ps i hsh)
    have e := sumV_pad K (fun t => itR C.L t (pt K ps t)) ps.length hz a j
    rw [← ha] at e
    exact (hsum j).trans ((horner_sum K C.L hL ps j).trans e.symm)
  · show casX K C.L G (Lpow C k (itR C.L t (pt K ps t))) j = K.mul (muC K k t) (Lpow C k (itR C.L t (pt K ps t)) j)
    rw [hX.2.2 _ _ (e2 t) j, e2 t j]
    cases pt_cases K ps t with
    | inl h => exact str_mu_hi K wt C.d C.L G hL hΛ hLw hc ps i k hN hg hkg t (short_le ps i t hsh h) j
    | inr h =>
      have z := itR_zero K C.L hL (k + t) _ h
      rw [zero_map K (casX K C.L G) hX _ z j, z j]
      lib_ring
  · show Lpow C k v j = sumV K (fun t => Lpow C k (itR C.L t (pt K ps t))) (i + 1) j
    have hz : ∀ t, ps.length ≤ t → ∀ j, itR C.L t (pt K ps t) j = K.zero := fun t ht j =>
      itR_zero K C.L hL t _ (pt_ge K ps t ht) j
    have hzL : ∀ t, ps.length ≤ t → ∀ j, Lpow C k (itR C.L t (pt K ps t)) j = K.zero := fun t ht j =>
      (lpow_eq K C hL k _ j).trans (itR_zero K C.L hL k _ (hz t ht) j)
    obtain ⟨a, ha⟩ := le_split (short_len ps i hsh)
    have e := sumV_pad K (fun t => Lpow C k (itR C.L t (pt K ps t))) ps.length hzL a j
    rw [← ha] at e
    have hs : ∀ j, v j = sumV K (fun t => itR C.L t (pt K ps t)) ps.length j := fun j =>
      (hsum j).trans (horner_sum K C.L hL ps j)
    have hLs : Lpow C k v j = Lpow C k (sumV K (fun t => itR C.L t (pt K ps t)) ps.length) j :=
      (lpow_eq K C hL k v j).trans ((itR_ext K C.L hL k _ _ hs j).trans (lpow_eq K C hL k _ j).symm)
    exact hLs.trans ((lpow_sumV K C hL k _ ps.length j).trans e.symm)
  · show lamPow G k (Lpow C k (itR C.L t (pt K ps t))) j = K.mul (prodSh K (kt k t) t k) (itR C.L t (pt K ps t) j)
    rw [pow_ext K G hΛ k _ _ (e1 t) j]
    cases pt_cases K ps t with
    | inl h =>
      obtain ⟨m', hs, hh, hl0⟩ := elem K wt C.L G hΛ t ps i k (short_le ps i t hsh h) hg hkg
      have hc' : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
          K.add (C.L (G v) i) (K.neg (G (C.L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m' + kt k t)))) (v i) := by
        rw [hs, hN]
        exact hc
      exact lam_shift K wt m' (kt k t) C.L G hL hΛ hLw hc' (pt K ps t) hh hl0 t k j
    | inr h =>
      rw [lamPow_zero K G hΛ k _ (itR_zero K C.L hL (t + k) _ h) j, itR_zero K C.L hL t _ h j]
      lib_ring

end

end SCBHstr

#print axioms SCBHstr.short_len
#print axioms SCBHstr.kt_le
#print axioms SCBHstr.pt_ge
#print axioms SCBHstr.pt_cases
#print axioms SCBHstr.itR_zero
#print axioms SCBHstr.lamPow_zero
#print axioms SCBHstr.itR_ext
#print axioms SCBHstr.lpow_sumV
#print axioms SCBHstr.sumV_pad
#print axioms SCBHstr.lefB_lef
