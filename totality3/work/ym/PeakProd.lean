/-
  ym/PeakProd — T45, UV2 step (b), all links: the mean of the action in a product of peaked link weights, for every certified Haar
  integral (ym/HaarE).
    Low n F, At n F   F depends on the links below n, on the link n only
    indep2        I(F F') = I(F) I(F') for F of the links below n and F' of the link n
    Pq            the product of the codes q_0 … q_{n−1}
    peak_one      I(Q²) = M^n when I(q_l²) = M for every link
    peak_at       I(Q² (1 − w_l)) = c M^n when I(q_l² (1 − w_l)) = c M
    peak_sum      **I(Q² S) ≤ (a |ls| c) I(Q²) when Σ_{l ∈ ls} a (1 − w_l) − S is certified**
  With ym/PeakMom, q_l = w_l^k and w = (1+x)/2 on SU(2), c = 3/(4k+6): the mean of the Wilson action is of order (number of links)/k,
  uniformly in the volume.  Lean 4 core only, no axioms.
-/
import ym.HaarE
import ym.B2Box
import ym.UVRec
import ym.R2aAbs
import ym.VThetaLo

namespace PeakProd

open YMChain LinkIntegral SU2Char Indep HaarE

def lo : Nat → Nat → List Bool
  | _, 0 => []
  | 0, m + 1 => false :: lo 0 m
  | n + 1, m + 1 => true :: lo n m

def ato : Nat → Nat → List Bool
  | _, 0 => []
  | 0, m + 1 => true :: lo 0 m
  | n + 1, m + 1 => false :: ato n m

theorem lo_len : ∀ m n, (lo n m).length = m
  | 0, _ => rfl
  | m + 1, 0 => congrArg Nat.succ (lo_len m 0)
  | m + 1, n + 1 => congrArg Nat.succ (lo_len m n)

theorem ato_len : ∀ m n, (ato n m).length = m
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => congrArg Nat.succ (lo_len m 0)
  | m + 1, n + 1 => congrArg Nat.succ (ato_len m n)

theorem lo_nth : ∀ m n l, l < n → l < m → Seeds.nthB (lo n m) l = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _ + 1, 0, _, _ => rfl
  | m + 1, n + 1, l + 1, h, h' => lo_nth m n l (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

theorem ato_nth : ∀ m n, n < m → Seeds.nthB (ato n m) n = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, n + 1, h => ato_nth m n (Nat.lt_of_succ_lt_succ h)

theorem lo_zero_disj : ∀ m, Factor.disjM (lo 0 m) (lo 0 m)
  | 0 => trivial
  | m + 1 => ⟨fun h => Bool.noConfusion h.1, lo_zero_disj m⟩

theorem lo_ato : ∀ m n, Factor.disjM (lo n m) (ato n m)
  | 0, _ => trivial
  | m + 1, 0 => ⟨fun h => Bool.noConfusion h.1, lo_zero_disj m⟩
  | m + 1, n + 1 => ⟨fun h => Bool.noConfusion h.2, lo_ato m n⟩

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

def Low (n : Nat) (F : List G → R) : Prop := ∀ c c', (∀ l, l < n → getO c l = getO c' l) → F c = F c'
def At (n : Nat) (F : List G → R) : Prop := ∀ c c', getO c n = getO c' n → F c = F c'

/-- **independence of one link from the links below it** -/
theorem indep2 (n : Nat) (hn : n < L) (F F' : H.A) (h : Low n (H.ev F)) (h' : At n (H.ev F')) : H.I (H.mul F F') = K.mul (H.I F) (H.I F') :=
  H.indep (lo n L) (ato n L) F F' (lo_len L n) (ato_len L n) (lo_ato L n)
    (fun c c' a => h c c' (fun l hl => a l (lo_nth L n l hl (Nat.lt_trans hl hn))))
    (fun c c' a => h' c c' (a n (ato_nth L n hn)))

/-- the product of the first n codes -/
def Pq (q : Nat → H.A) : Nat → H.A
  | 0 => H.const K.one
  | n + 1 => H.mul (Pq q n) (q n)

theorem low_Pq (q : Nat → H.A) (hq : ∀ i, At i (H.ev (q i))) : ∀ n, Low n (H.ev (Pq K O H q n))
  | 0 => fun c c' _ => by
    show H.ev (H.const K.one) c = H.ev (H.const K.one) c'
    rw [H.ev_const, H.ev_const]
  | n + 1 => fun c c' e => by
    show H.ev (H.mul (Pq K O H q n) (q n)) c = H.ev (H.mul (Pq K O H q n) (q n)) c'
    rw [H.ev_mul, H.ev_mul, low_Pq q hq n c c' (fun l hl => e l (Nat.lt_succ_of_lt hl)), hq n c c' (e n (Nat.lt_succ_self n))]

theorem low_sq (n : Nat) (F : H.A) (h : Low n (H.ev F)) : Low n (H.ev (H.mul F F)) := fun c c' e => by
  rw [H.ev_mul, H.ev_mul, h c c' e]

theorem at_sq (n : Nat) (F : H.A) (h : At n (H.ev F)) : At n (H.ev (H.mul F F)) := fun c c' e => by
  rw [H.ev_mul, H.ev_mul, h c c' e]

/-- 1 − w -/
def cm (w : H.A) : H.A := H.add (H.const K.one) (H.neg w)

theorem ev_cm (w : H.A) (c : List G) : H.ev (cm K O H w) c = K.add K.one (K.neg (H.ev w c)) := by
  unfold cm
  rw [H.ev_add, H.ev_const, H.ev_neg]

theorem at_cm (n : Nat) (w : H.A) (h : At n (H.ev w)) : At n (H.ev (cm K O H w)) := fun c c' e => by
  rw [ev_cm, ev_cm, h c c' e]

/-- **the integral of the product weight** -/
theorem peak_one (q : Nat → H.A) (hq : ∀ i, At i (H.ev (q i))) (M : R) (hM : ∀ i, i < L → H.I (H.mul (q i) (q i)) = M) :
    ∀ n, n ≤ L → H.I (H.mul (Pq K O H q n) (Pq K O H q n)) = pwR K M n
  | 0, _ => by
    rw [H.I_ext _ (H.const K.one) (fun c => by
      show H.ev (H.mul (H.const K.one) (H.const K.one)) c = _
      rw [H.ev_mul, H.ev_const, K.one_mul]), H.I_one]
    rfl
  | n + 1, h => by
    rw [H.I_ext _ (H.mul (H.mul (Pq K O H q n) (Pq K O H q n)) (H.mul (q n) (q n))) (fun c => by
        show H.ev (H.mul (H.mul (Pq K O H q n) (q n)) (H.mul (Pq K O H q n) (q n))) c = _
        rw [H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul]
        lib_ring),
      indep2 K O H n h _ _ (low_sq K O H n _ (low_Pq K O H q hq n)) (at_sq K O H n _ (hq n)), peak_one q hq M hM n (Nat.le_of_succ_le h), hM n h]
    rfl

/-- **one factor 1 − w_l costs the factor c** -/
theorem peak_at (q w : Nat → H.A) (hq : ∀ i, At i (H.ev (q i))) (hw : ∀ i, At i (H.ev (w i))) (M c : R)
    (hM : ∀ i, i < L → H.I (H.mul (q i) (q i)) = M) (hc : ∀ i, i < L → H.I (H.mul (H.mul (q i) (q i)) (cm K O H (w i))) = K.mul c M) :
    ∀ n, n ≤ L → ∀ l, l < n → H.I (H.mul (H.mul (Pq K O H q n) (Pq K O H q n)) (cm K O H (w l))) = K.mul c (pwR K M n)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, l, hl => by
    have lq := low_sq K O H n _ (low_Pq K O H q hq n)
    cases Nat.lt_or_ge l n with
    | inl g =>
      rw [H.I_ext _ (H.mul (H.mul (H.mul (Pq K O H q n) (Pq K O H q n)) (cm K O H (w l))) (H.mul (q n) (q n))) (fun x => by
          show H.ev (H.mul (H.mul (H.mul (Pq K O H q n) (q n)) (H.mul (Pq K O H q n) (q n))) (cm K O H (w l))) x = _
          rw [H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul]
          lib_ring),
        indep2 K O H n h _ _ (fun x x' e => by
          rw [H.ev_mul (H.mul (Pq K O H q n) (Pq K O H q n)), H.ev_mul (H.mul (Pq K O H q n) (Pq K O H q n)), lq x x' e, at_cm K O H l _ (hw l) x x' (e l g)])
          (at_sq K O H n _ (hq n)), peak_at q w hq hw M c hM hc n (Nat.le_of_succ_le h) l g, hM n h]
      show K.mul (K.mul c (pwR K M n)) M = K.mul c (K.mul (pwR K M n) M)
      lib_ring
    | inr g =>
      have e : l = n := Nat.le_antisymm (Nat.le_of_lt_succ hl) g
      subst e
      rw [H.I_ext _ (H.mul (H.mul (Pq K O H q l) (Pq K O H q l)) (H.mul (H.mul (q l) (q l)) (cm K O H (w l)))) (fun x => by
          show H.ev (H.mul (H.mul (H.mul (Pq K O H q l) (q l)) (H.mul (Pq K O H q l) (q l))) (cm K O H (w l))) x = _
          rw [H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul]
          lib_ring),
        indep2 K O H l h _ _ lq (fun x x' e => by
          rw [H.ev_mul (H.mul (q l) (q l)), H.ev_mul (H.mul (q l) (q l)), at_sq K O H l _ (hq l) x x' e, at_cm K O H l _ (hw l) x x' e]),
        peak_one K O H q hq M hM l (Nat.le_of_succ_le h), hc l h]
      show K.mul (pwR K M l) (K.mul c M) = K.mul c (K.mul (pwR K M l) M)
      lib_ring

/-- Σ_{l ∈ ls} a (1 − w_l) -/
def sumW (w : Nat → H.A) (a : R) : List Nat → H.A
  | [] => H.const K.zero
  | l :: r => H.add (H.mul (H.const a) (cm K O H (w l))) (sumW w a r)

theorem I_sumW (w : Nat → H.A) (a : R) (F : H.A) (x : R) : ∀ ls : List Nat, (∀ l, l ∈ ls → H.I (H.mul F (cm K O H (w l))) = x) →
    H.I (H.mul F (sumW K O H w a ls)) = K.mul (cN K ls.length) (K.mul a x)
  | [], _ => by
    rw [H.I_ext _ (H.const K.zero) (fun c => by
      show H.ev (H.mul F (H.const K.zero)) c = _
      rw [H.ev_mul, H.ev_const]
      lib_ring), I_zero K O H]
    show K.zero = K.mul K.zero _
    lib_ring
  | l :: r, h => by
    rw [H.I_ext _ (H.add (H.mul (H.const a) (H.mul F (cm K O H (w l)))) (H.mul F (sumW K O H w a r))) (fun c => by
        show H.ev (H.mul F (H.add (H.mul (H.const a) (cm K O H (w l))) (sumW K O H w a r))) c = _
        rw [H.ev_mul, H.ev_add, H.ev_add, H.ev_mul, H.ev_mul, H.ev_mul, H.ev_mul]
        lib_ring),
      H.I_add, H.I_smul, h l (List.Mem.head r), I_sumW w a F x r (fun m hm => h m (List.Mem.tail l hm))]
    show _ = K.mul (K.add K.one (cN K r.length)) _
    lib_ring

/-- **the mean of the action in the peaked weight** -/
theorem peak_sum (q w : Nat → H.A) (hq : ∀ i, At i (H.ev (q i))) (hw : ∀ i, At i (H.ev (w i))) (M c a : R)
    (hM : ∀ i, i < L → H.I (H.mul (q i) (q i)) = M) (hc : ∀ i, i < L → H.I (H.mul (H.mul (q i) (q i)) (cm K O H (w i))) = K.mul c M)
    (ls : List Nat) (hl : ∀ l, l ∈ ls → l < L) (S : H.A) (hS : H.Cert (H.add (sumW K O H w a ls) (H.neg S))) :
    O.le (H.I (H.mul (H.mul (Pq K O H q L) (Pq K O H q L)) S))
      (K.mul (K.mul (cN K ls.length) (K.mul a c)) (H.I (H.mul (Pq K O H q L) (Pq K O H q L)))) := by
  have p := H.I_pos _ (H.cert_mul _ _ (H.cert_sq (Pq K O H q L)) hS)
  rw [H.I_ext _ (H.add (H.mul (H.mul (Pq K O H q L) (Pq K O H q L)) (sumW K O H w a ls)) (H.neg (H.mul (H.mul (Pq K O H q L) (Pq K O H q L)) S))) (fun x => by
      rw [H.ev_mul (H.mul (Pq K O H q L) (Pq K O H q L)), H.ev_add, H.ev_add, H.ev_neg, H.ev_neg, H.ev_mul (H.mul (Pq K O H q L) (Pq K O H q L)),
        H.ev_mul (H.mul (Pq K O H q L) (Pq K O H q L))]
      lib_ring), H.I_add, HaarE.I_neg K O H,
    I_sumW K O H w a _ (K.mul c (pwR K M L)) ls (fun l h => peak_at K O H q w hq hw M c hM hc L (Nat.le_refl _) l (hl l h))] at p
  rw [peak_one K O H q hq M hM L (Nat.le_refl _)]
  refine O.le_trans _ _ _ (VThetaLo.le_of_sub_nn K O _ _ p) (R2aAbs.leq K O _ _ (by lib_ring))

end PeakProd

#print axioms PeakProd.indep2
#print axioms PeakProd.peak_one
#print axioms PeakProd.peak_at
#print axioms PeakProd.I_sumW
#print axioms PeakProd.peak_sum
