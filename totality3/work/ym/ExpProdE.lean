/-
  ym/ExpProdE — T45C-g1 step 34 (Wilson weight, part 2): the truncated exponential of a sum against the product of
  the truncated exponentials, with a certified bound.  E_N(x) = Σ_{k≤N} c_k x^k with c_0 = 1, c_k ≥ 0 and the
  exponential law c_n (x + y)^n = Σ_{i+j=n} c_i x^i c_j y^j (for c_k = 1/k!: lib ExpBinom.et_binom).  Then
      Π_{p<P} E_N(x_p) − E_N(Σ_{p<P} x_p)
  is a polynomial with nonnegative coefficients (an explicit expression tree), so for codes with |X_p| ≤ b_p certified
  the difference of the two weights is certified bounded by Π E_N(b_p) − E_N(Σ b_p).
    PE, evR, evA, PosC       expression trees, their values in R and as codes, nonnegative constants
    bd_evA                   |X_i| ≤ b_i certified ⇒ |tree(X)| ≤ tree(b) certified (nonnegative constants)
    sumR_split, sumR_append  finite sums
    tri_eq                   Σ_{n≤N} conv(a,b)(n) = Tri(a,b,N)  (triangle form)
    dif_eq                   (Σ_{i≤N} a_i)(Σ_{j≤N+K} b_j) − Tri(a,b,N) = value of the tree difE
    dE_eq                    value of dE P = Π_{p<P} E_N(x_p) − E_N(Σ_{p<P} x_p)
    bd_prod_sum              the certified bound of the difference of the two weight codes
    I_prod_sum               |I(F·ΠE_N(X_p)) − I(F·E_N(ΣX_p))| ≤ C (Π E_N(b_p) − E_N(Σ b_p)) when |F| ≤ C
  Lean 4 core only, no axioms.
-/
import ym.BoundE

namespace ExpProdE

open YMChain HaarE BoundE LinkIntegral

/-- polynomial expression trees with constant leaves -/
inductive PE (R : Type) where
  | c : R → PE R
  | v : Nat → PE R
  | add : PE R → PE R → PE R
  | mul : PE R → PE R → PE R

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def evR (x : Nat → R) : PE R → R
  | .c a => a
  | .v i => x i
  | .add e f => K.add (evR x e) (evR x f)
  | .mul e f => K.mul (evR x e) (evR x f)

def PosC : PE R → Prop
  | .c a => O.le K.zero a
  | .v _ => True
  | .add e f => PosC e ∧ PosC f
  | .mul e f => PosC e ∧ PosC f

/-! ## finite sums -/

/-- Σ_{k<n} f k -/
def sumR (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumR f n) (f n)

theorem sumR_split (f : Nat → R) : ∀ n, sumR K f (n + 1) = K.add (f 0) (sumR K (fun k => f (k + 1)) n)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | n + 1 => by
    show K.add (sumR K f (n + 1)) (f (n + 1)) = K.add (f 0) (K.add (sumR K (fun k => f (k + 1)) n) (f (n + 1)))
    rw [sumR_split f n]
    generalize f 0 = a; generalize f (n + 1) = b; generalize sumR K (fun k => f (k + 1)) n = s
    lib_ring

theorem sumR_append (f : Nat → R) (n : Nat) : ∀ k, sumR K f (n + k) = K.add (sumR K f n) (sumR K (fun j => f (j + n)) k)
  | 0 => by show sumR K f n = K.add (sumR K f n) K.zero; lib_ring
  | k + 1 => by
    show K.add (sumR K f (n + k)) (f (n + k)) = K.add (sumR K f n) (K.add (sumR K (fun j => f (j + n)) k) (f (k + n)))
    rw [sumR_append f n k, Nat.add_comm n k]
    generalize f (k + n) = a; generalize sumR K f n = s; generalize sumR K (fun j => f (j + n)) k = t
    lib_ring

theorem sumR_add (f g : Nat → R) : ∀ n, sumR K (fun k => K.add (f k) (g k)) n = K.add (sumR K f n) (sumR K g n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show K.add (sumR K (fun k => K.add (f k) (g k)) n) (K.add (f n) (g n)) = K.add (K.add (sumR K f n) (f n)) (K.add (sumR K g n) (g n))
    rw [sumR_add f g n]
    generalize f n = a; generalize g n = b; generalize sumR K f n = s; generalize sumR K g n = t
    lib_ring

theorem sumR_smul (a : R) (f : Nat → R) : ∀ n, sumR K (fun k => K.mul a (f k)) n = K.mul a (sumR K f n)
  | 0 => by show K.zero = K.mul a K.zero; lib_ring
  | n + 1 => by
    show K.add (sumR K (fun k => K.mul a (f k)) n) (K.mul a (f n)) = K.mul a (K.add (sumR K f n) (f n))
    rw [sumR_smul a f n]
    generalize f n = b; generalize sumR K f n = s
    lib_ring

theorem sumR_ext (f g : Nat → R) (e : ∀ k, f k = g k) : ∀ n, sumR K f n = sumR K g n
  | 0 => rfl
  | n + 1 => by show K.add (sumR K f n) (f n) = K.add (sumR K g n) (g n); rw [sumR_ext f g e n, e n]

/-- Cauchy product (the recursion of lib ConvAnti.conv) -/
def conv : (Nat → R) → (Nat → R) → Nat → R
  | a, b, 0 => K.mul (a 0) (b 0)
  | a, b, k + 1 => K.add (K.mul (a 0) (b (k + 1))) (conv (fun i => a (i + 1)) b k)

/-- pointwise-equal factors give equal Cauchy products (no function extensionality) -/
theorem conv_ext : ∀ (k : Nat) (a a' b b' : Nat → R), (∀ i, a i = a' i) → (∀ j, b j = b' j) → conv K a b k = conv K a' b' k
  | 0, a, a', b, b', ha, hb => by show K.mul (a 0) (b 0) = K.mul (a' 0) (b' 0); rw [ha 0, hb 0]
  | k + 1, a, a', b, b', ha, hb => by
    show K.add (K.mul (a 0) (b (k + 1))) (conv K (fun i => a (i + 1)) b k)
      = K.add (K.mul (a' 0) (b' (k + 1))) (conv K (fun i => a' (i + 1)) b' k)
    rw [ha 0, hb (k + 1), conv_ext k (fun i => a (i + 1)) (fun i => a' (i + 1)) b b' (fun i => ha (i + 1)) hb]

/-- triangle form: Tri(a,b,N) = Σ_{i≤N} a_i Σ_{j≤N−i} b_j -/
def tri : (Nat → R) → (Nat → R) → Nat → R
  | a, b, 0 => K.mul (a 0) (b 0)
  | a, b, N + 1 => K.add (K.mul (a 0) (sumR K b (N + 2))) (tri (fun i => a (i + 1)) b N)

theorem tri_eq : ∀ N (a b : Nat → R), sumR K (conv K a b) (N + 1) = tri K a b N
  | 0, a, b => by show K.add K.zero (K.mul (a 0) (b 0)) = K.mul (a 0) (b 0); lib_ring
  | N + 1, a, b => by
    rw [sumR_split K (conv K a b) (N + 1)]
    have e1 : sumR K (fun k => conv K a b (k + 1)) (N + 1)
        = sumR K (fun k => K.add (K.mul (a 0) (b (k + 1))) (conv K (fun i => a (i + 1)) b k)) (N + 1) :=
      sumR_ext K _ _ (fun k => rfl) (N + 1)
    rw [e1, sumR_add, sumR_smul, tri_eq N (fun i => a (i + 1)) b]
    show K.add (K.mul (a 0) (b 0)) (K.add (K.mul (a 0) (sumR K (fun k => b (k + 1)) (N + 1))) (tri K (fun i => a (i + 1)) b N))
      = K.add (K.mul (a 0) (sumR K b (N + 1 + 1))) (tri K (fun i => a (i + 1)) b N)
    rw [sumR_split K b (N + 1)]
    generalize a 0 = x; generalize b 0 = y; generalize sumR K (fun k => b (k + 1)) (N + 1) = s
    generalize tri K (fun i => a (i + 1)) b N = t
    lib_ring

/-! ## trees -/

/-- Σ_{k<n} f k as a tree -/
def sumE (f : Nat → PE R) : Nat → PE R
  | 0 => .c K.zero
  | n + 1 => .add (sumE f n) (f n)

theorem sumE_ev (x : Nat → R) (f : Nat → PE R) : ∀ n, evR K x (sumE K f n) = sumR K (fun k => evR K x (f k)) n
  | 0 => rfl
  | n + 1 => by
    show K.add (evR K x (sumE K f n)) (evR K x (f n)) = _
    rw [sumE_ev x f n]; rfl

theorem sumE_pos (f : Nat → PE R) (hf : ∀ k, PosC K O (f k)) : ∀ n, PosC K O (sumE K f n)
  | 0 => O.le_refl _
  | n + 1 => ⟨sumE_pos f hf n, hf n⟩

/-- e^k as a tree -/
def powE (e : PE R) : Nat → PE R
  | 0 => .c K.one
  | k + 1 => .mul (powE e k) e

theorem powE_ev (x : Nat → R) (e : PE R) : ∀ k, evR K x (powE K e k) = pwR K (evR K x e) k
  | 0 => rfl
  | k + 1 => by
    show K.mul (evR K x (powE K e k)) (evR K x e) = K.mul (pwR K (evR K x e) k) (evR K x e)
    rw [powE_ev x e k]

theorem powE_pos (h1 : O.le K.zero K.one) (e : PE R) (he : PosC K O e) : ∀ k, PosC K O (powE K e k)
  | 0 => h1
  | k + 1 => ⟨powE_pos h1 e he k, he⟩

/-- the difference tree: value (Σ_{i≤N} a_i)(Σ_{j≤N+K} b_j) − Tri(a,b,N) -/
def difE : (Nat → PE R) → (Nat → PE R) → Nat → Nat → PE R
  | a, b, 0, K' => .mul (a 0) (sumE K (fun j => b (j + 1)) K')
  | a, b, N + 1, K' => .add (.mul (a 0) (sumE K (fun j => b (j + (N + 2))) K')) (difE (fun i => a (i + 1)) b N (K' + 1))

theorem difE_pos (a b : Nat → PE R) (ha : ∀ k, PosC K O (a k)) (hb : ∀ k, PosC K O (b k)) :
    ∀ N K', PosC K O (difE K a b N K')
  | 0, K' => ⟨ha 0, sumE_pos K O _ (fun j => hb (j + 1)) K'⟩
  | N + 1, K' => ⟨⟨ha 0, sumE_pos K O _ (fun j => hb (j + (N + 2))) K'⟩,
      difE_pos (fun i => a (i + 1)) b (fun i => ha (i + 1)) hb N (K' + 1)⟩

theorem dif_eq (x : Nat → R) : ∀ N (a b : Nat → PE R) K',
    K.add (evR K x (difE K a b N K')) (tri K (fun i => evR K x (a i)) (fun j => evR K x (b j)) N)
      = K.mul (sumR K (fun i => evR K x (a i)) (N + 1)) (sumR K (fun j => evR K x (b j)) (N + K' + 1))
  | 0, a, b, K' => by
    show K.add (K.mul (evR K x (a 0)) (evR K x (sumE K (fun j => b (j + 1)) K'))) (K.mul (evR K x (a 0)) (evR K x (b 0)))
      = K.mul (K.add K.zero (evR K x (a 0))) (sumR K (fun j => evR K x (b j)) (0 + K' + 1))
    rw [sumE_ev, Nat.zero_add, sumR_split K (fun j => evR K x (b j)) K']
    generalize evR K x (a 0) = u; generalize evR K x (b 0) = w
    generalize sumR K (fun k => evR K x (b (k + 1))) K' = s
    lib_ring
  | N + 1, a, b, K' => by
    have ih := dif_eq x N (fun i => a (i + 1)) b (K' + 1)
    show K.add (K.add (K.mul (evR K x (a 0)) (evR K x (sumE K (fun j => b (j + (N + 2))) K')))
        (evR K x (difE K (fun i => a (i + 1)) b N (K' + 1))))
        (K.add (K.mul (evR K x (a 0)) (sumR K (fun j => evR K x (b j)) (N + 2)))
          (tri K (fun i => evR K x (a (i + 1))) (fun j => evR K x (b j)) N))
      = K.mul (sumR K (fun i => evR K x (a i)) (N + 1 + 1)) (sumR K (fun j => evR K x (b j)) (N + 1 + K' + 1))
    rw [sumE_ev, sumR_split K (fun i => evR K x (a i)) (N + 1)]
    have e2 : N + 1 + K' + 1 = (N + 2) + K' := by
      rw [Nat.add_assoc N 1 K', Nat.add_comm 1 K', ← Nat.add_assoc N K' 1, Nat.add_assoc (N + K') 1 1,
        Nat.add_assoc N 2 K', Nat.add_comm 2 K', ← Nat.add_assoc N K' 2]
    have e3 : N + (K' + 1) + 1 = (N + 2) + K' := by
      rw [← Nat.add_assoc N K' 1, Nat.add_assoc (N + K') 1 1, Nat.add_assoc N 2 K', Nat.add_comm 2 K',
        ← Nat.add_assoc N K' 2]
    rw [e3] at ih
    rw [e2, sumR_append K (fun j => evR K x (b j)) (N + 2) K']
    rw [sumR_append K (fun j => evR K x (b j)) (N + 2) K'] at ih
    generalize evR K x (difE K (fun i => a (i + 1)) b N (K' + 1)) = d at ih ⊢
    generalize tri K (fun i => evR K x (a (i + 1))) (fun j => evR K x (b j)) N = t at ih ⊢
    generalize sumR K (fun k => evR K x (a (k + 1))) (N + 1) = sa at ih ⊢
    generalize sumR K (fun j => evR K x (b j)) (N + 2) = sb at ih ⊢
    generalize sumR K (fun j => evR K x (b (j + (N + 2)))) K' = sc at ih ⊢
    generalize evR K x (a 0) = u
    have ih' : d = K.add (K.mul sa (K.add sb sc)) (K.neg t) := by
      rw [← ih]; lib_ring
    rw [ih']
    lib_ring

/-! ## truncated exponentials -/

variable (cf : Nat → R)

/-- E_N(e) = Σ_{k≤N} c_k e^k as a tree -/
def expE (N : Nat) (e : PE R) : PE R := sumE K (fun k => .mul (.c (cf k)) (powE K e k)) (N + 1)

/-- E_N(x) in R -/
def expR (N : Nat) (x : R) : R := sumR K (fun k => K.mul (cf k) (pwR K x k)) (N + 1)

theorem expE_ev (x : Nat → R) (N : Nat) (e : PE R) : evR K x (expE K cf N e) = expR K cf N (evR K x e) := by
  unfold expE expR
  rw [sumE_ev]
  exact sumR_ext K _ _ (fun k => by
    show K.mul (cf k) (evR K x (powE K e k)) = _
    rw [powE_ev]) (N + 1)

theorem expE_pos (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (N : Nat) (e : PE R) (he : PosC K O e) :
    PosC K O (expE K cf N e) :=
  sumE_pos K O (fun k => .mul (.c (cf k)) (powE K e k))
    (fun k => (⟨hc k, powE_pos K O h1 e he k⟩ : PosC K O (PE.mul (.c (cf k)) (powE K e k)))) (N + 1)

/-- Σ_{p<P} v_p -/
def sumV (P : Nat) : PE R := sumE K (fun p => .v p) P

/-- Π_{p<P} E_N(v_p) -/
def prodE (N : Nat) : Nat → PE R
  | 0 => .c K.one
  | P + 1 => .mul (prodE N P) (expE K cf N (.v P))

/-- the difference tree Π_{p<P} E_N(v_p) − E_N(Σ_{p<P} v_p) -/
def dE (N : Nat) : Nat → PE R
  | 0 => .c K.zero
  | P + 1 => .add (.mul (dE N P) (expE K cf N (.v P)))
      (difE K (fun i => .mul (.c (cf i)) (powE K (sumV K P) i)) (fun j => .mul (.c (cf j)) (powE K (.v P) j)) N 0)

/-- Π_{p<P} E_N(x_p) in R -/
def prodR (N : Nat) (x : Nat → R) : Nat → R
  | 0 => K.one
  | P + 1 => K.mul (prodR N x P) (expR K cf N (x P))

theorem prodE_ev (x : Nat → R) (N : Nat) : ∀ P, evR K x (prodE K cf N P) = prodR K cf N x P
  | 0 => rfl
  | P + 1 => by
    show K.mul (evR K x (prodE K cf N P)) (evR K x (expE K cf N (.v P))) = _
    rw [prodE_ev x N P, expE_ev]; rfl

theorem sumV_ev (x : Nat → R) (P : Nat) : evR K x (sumV K P) = sumR K x P := by
  unfold sumV; rw [sumE_ev]; rfl

/-- **the exponential-law difference**: with c_0 = 1 and the law, dE has the value Π E_N(x_p) − E_N(Σ x_p) -/
theorem dE_eq (h0 : cf 0 = K.one)
    (hlaw : ∀ (u w : R) n, K.mul (cf n) (pwR K (K.add u w) n)
      = conv K (fun i => K.mul (cf i) (pwR K u i)) (fun j => K.mul (cf j) (pwR K w j)) n)
    (x : Nat → R) (N : Nat) : ∀ P,
    K.add (evR K x (dE K cf N P)) (expR K cf N (sumR K x P)) = prodR K cf N x P
  | 0 => by
    show K.add K.zero (sumR K (fun k => K.mul (cf k) (pwR K K.zero k)) (N + 1)) = K.one
    rw [sumR_split]
    have z : ∀ n, sumR K (fun k => K.mul (cf (k + 1)) (pwR K K.zero (k + 1))) n = K.zero := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        show K.add (sumR K (fun k => K.mul (cf (k + 1)) (pwR K K.zero (k + 1))) n)
          (K.mul (cf (n + 1)) (K.mul (pwR K K.zero n) K.zero)) = K.zero
        rw [ih]; lib_ring
    rw [z N, h0]
    show K.add K.zero (K.add (K.mul K.one K.one) K.zero) = K.one
    lib_ring
  | P + 1 => by
    have ih := dE_eq h0 hlaw x N P
    have hd := dif_eq K x N (fun i => .mul (.c (cf i)) (powE K (sumV K P) i))
      (fun j => .mul (.c (cf j)) (powE K (.v P) j)) 0
    have ht := tri_eq K N (fun i => evR K x (.mul (.c (cf i)) (powE K (sumV K P) i)))
      (fun j => evR K x (.mul (.c (cf j)) (powE K (.v P) j)))
    have hs : sumR K (conv K (fun i => evR K x (.mul (.c (cf i)) (powE K (sumV K P) i)))
        (fun j => evR K x (.mul (.c (cf j)) (powE K (.v P) j)))) (N + 1) = expR K cf N (sumR K x (P + 1)) := by
      unfold expR
      refine sumR_ext K _ _ (fun n => ?_) (N + 1)
      show _ = K.mul (cf n) (pwR K (K.add (sumR K x P) (x P)) n)
      rw [hlaw]
      exact conv_ext K n _ _ _ _
        (fun i => by show K.mul (cf i) (evR K x (powE K (sumV K P) i)) = _; rw [powE_ev, sumV_ev])
        (fun j => by show K.mul (cf j) (evR K x (powE K (.v P) j)) = _; rw [powE_ev]; rfl)
    rw [← ht, hs] at hd
    have ha : sumR K (fun i => evR K x (PE.mul (.c (cf i)) (powE K (sumV K P) i))) (N + 1) = expR K cf N (sumR K x P) :=
      sumR_ext K _ _ (fun i => by show K.mul (cf i) (evR K x (powE K (sumV K P) i)) = _; rw [powE_ev, sumV_ev]) (N + 1)
    have hb : sumR K (fun j => evR K x (PE.mul (.c (cf j)) (powE K (.v P) j))) (N + 0 + 1) = expR K cf N (x P) :=
      sumR_ext K _ _ (fun j => by show K.mul (cf j) (evR K x (powE K (.v P) j)) = _; rw [powE_ev]; rfl) (N + 1)
    rw [ha, hb] at hd
    show K.add (K.add (K.mul (evR K x (dE K cf N P)) (evR K x (expE K cf N (.v P))))
        (evR K x (difE K (fun i => .mul (.c (cf i)) (powE K (sumV K P) i)) (fun j => .mul (.c (cf j)) (powE K (.v P) j)) N 0)))
        (expR K cf N (sumR K x (P + 1)))
      = K.mul (prodR K cf N x P) (expR K cf N (x P))
    rw [expE_ev]
    show K.add (K.add (K.mul (evR K x (dE K cf N P)) (expR K cf N (x P))) _) _ = _
    rw [← ih]
    generalize evR K x (difE K (fun i => .mul (.c (cf i)) (powE K (sumV K P) i)) (fun j => .mul (.c (cf j)) (powE K (.v P) j)) N 0) = d at hd ⊢
    generalize expR K cf N (sumR K x (P + 1)) = A at hd ⊢
    generalize expR K cf N (sumR K x P) = B at hd ⊢
    generalize expR K cf N (x P) = C at hd ⊢
    generalize evR K x (dE K cf N P) = D
    have hd' : d = K.add (K.mul B C) (K.neg A) := by rw [← hd]; lib_ring
    rw [hd']
    lib_ring

theorem dE_pos (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (N : Nat) : ∀ P, PosC K O (dE K cf N P)
  | 0 => O.le_refl _
  | P + 1 => ⟨⟨dE_pos h1 hc N P, expE_pos K O cf h1 hc N (PE.v P) trivial⟩,
      difE_pos K O (fun i => .mul (.c (cf i)) (powE K (sumV K P) i)) (fun j => .mul (.c (cf j)) (powE K (.v P) j))
        (fun i => (⟨hc i, powE_pos K O h1 (sumV K P) (sumE_pos K O (fun p => .v p) (fun _ => trivial) P) i⟩
          : PosC K O (PE.mul (.c (cf i)) (powE K (sumV K P) i))))
        (fun j => (⟨hc j, powE_pos K O h1 (PE.v P) trivial j⟩ : PosC K O (PE.mul (.c (cf j)) (powE K (.v P) j)))) N 0⟩

/-! ## codes -/

variable {G : Type} {L : Nat} (H : HaarE K O G L)

def evA (X : Nat → H.A) : PE R → H.A
  | .c a => H.const a
  | .v i => X i
  | .add e f => H.add (evA X e) (evA X f)
  | .mul e f => H.mul (evA X e) (evA X f)

theorem ev_evA (X : Nat → H.A) (y : List G) : ∀ e : PE R, H.ev (evA K O H X e) y = evR K (fun i => H.ev (X i) y) e
  | .c a => H.ev_const a y
  | .v _ => rfl
  | .add e f => by show H.ev (H.add _ _) y = _; rw [H.ev_add, ev_evA X y e, ev_evA X y f]; rfl
  | .mul e f => by show H.ev (H.mul _ _) y = _; rw [H.ev_mul, ev_evA X y e, ev_evA X y f]; rfl

/-- **certified bounds through a tree with nonnegative constants** -/
theorem bd_evA (b : Nat → R) (X : Nat → H.A) (hb : ∀ i, Bd K O H (b i) (X i)) :
    ∀ e : PE R, PosC K O e → Bd K O H (evR K b e) (evA K O H X e)
  | .c a, ha => by
    constructor
    · exact H.cert_ext (H.const K.zero) _ (fun y => by
        show H.ev (H.const K.zero) y = H.ev (H.add (H.const a) (H.neg (H.const a))) y
        ev_norm; lib_ring) (H.cert_const _ (O.le_refl _))
    · exact H.cert_add _ _ (H.cert_const _ ha) (H.cert_const _ ha)
  | .v i, _ => hb i
  | .add e f, ⟨he, hf⟩ => bd_add K O H _ _ _ _ (bd_evA b X hb e he) (bd_evA b X hb f hf)
  | .mul e f, ⟨he, hf⟩ => bd_mul K O H _ _ _ _ (bd_evA b X hb e he) (bd_evA b X hb f hf)

/-- **the two Wilson-type weights differ by a certified bounded code**:
    |Π_{p<P} E_N(X_p) − E_N(Σ_{p<P} X_p)| ≤ Π E_N(b_p) − E_N(Σ b_p) -/
theorem bd_prod_sum (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (h0 : cf 0 = K.one)
    (hlaw : ∀ (u w : R) n, K.mul (cf n) (pwR K (K.add u w) n)
      = conv K (fun i => K.mul (cf i) (pwR K u i)) (fun j => K.mul (cf j) (pwR K w j)) n)
    (b : Nat → R) (X : Nat → H.A) (hb : ∀ i, Bd K O H (b i) (X i)) (N P : Nat) :
    Bd K O H (K.add (prodR K cf N b P) (K.neg (expR K cf N (sumR K b P))))
      (H.add (evA K O H X (prodE K cf N P)) (H.neg (evA K O H X (expE K cf N (sumV K P))))) := by
  have hB := bd_evA K O H b X hb (dE K cf N P) (dE_pos K O cf h1 hc N P)
  have e1 : evR K b (dE K cf N P) = K.add (prodR K cf N b P) (K.neg (expR K cf N (sumR K b P))) := by
    rw [← dE_eq K cf h0 hlaw b N P]
    generalize evR K b (dE K cf N P) = d; generalize expR K cf N (sumR K b P) = a
    lib_ring
  rw [e1] at hB
  refine bd_ext K O H _ _ _ (fun y => ?_) hB
  ev_norm
  rw [ev_evA, ev_evA, ev_evA, prodE_ev, expE_ev, sumV_ev]
  rw [← dE_eq K cf h0 hlaw (fun i => H.ev (X i) y) N P]
  generalize evR K (fun i => H.ev (X i) y) (dE K cf N P) = d
  generalize expR K cf N (sumR K (fun i => H.ev (X i) y) P) = a
  lib_ring

/-- **the integrals against the two weights are close**: |F| ≤ C certified ⇒
    |I(F·Π E_N(X_p)) − I(F·E_N(Σ X_p))| ≤ C (Π E_N(b_p) − E_N(Σ b_p)) -/
theorem I_prod_sum (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (h0 : cf 0 = K.one)
    (hlaw : ∀ (u w : R) n, K.mul (cf n) (pwR K (K.add u w) n)
      = conv K (fun i => K.mul (cf i) (pwR K u i)) (fun j => K.mul (cf j) (pwR K w j)) n)
    (b : Nat → R) (X : Nat → H.A) (hb : ∀ i, Bd K O H (b i) (X i)) (N P : Nat) (C : R) (F : H.A) (hF : Bd K O H C F) :
    let Dl := K.add (H.I (H.mul F (evA K O H X (prodE K cf N P)))) (K.neg (H.I (H.mul F (evA K O H X (expE K cf N (sumV K P))))))
    let T := K.mul C (K.add (prodR K cf N b P) (K.neg (expR K cf N (sumR K b P))))
    O.le (K.neg T) Dl ∧ O.le Dl T := by
  have hm := bd_mul K O H _ _ _ _ hF (bd_prod_sum K O cf H h1 hc h0 hlaw b X hb N P)
  have hI := bd_I K O H _ _ hm
  have e : H.I (H.mul F (H.add (evA K O H X (prodE K cf N P)) (H.neg (evA K O H X (expE K cf N (sumV K P))))))
      = K.add (H.I (H.mul F (evA K O H X (prodE K cf N P)))) (K.neg (H.I (H.mul F (evA K O H X (expE K cf N (sumV K P)))))) := by
    rw [← I_neg K O H, ← H.I_add]
    exact H.I_ext _ _ (fun y => by ev_norm; lib_ring)
  rw [e] at hI
  intro _ _
  exact hI

end ExpProdE

#print axioms ExpProdE.sumR_split
#print axioms ExpProdE.sumR_append
#print axioms ExpProdE.tri_eq
#print axioms ExpProdE.dif_eq
#print axioms ExpProdE.dE_eq
#print axioms ExpProdE.dE_pos
#print axioms ExpProdE.bd_evA
#print axioms ExpProdE.bd_prod_sum
#print axioms ExpProdE.I_prod_sum
