/-
  ym/CBMKern — T45, G69b3g: the box-chain kernel of CBMEven is nonnegative, hence CB-M at every even N
  and (A) at every odd n, for every v-good list of every length.
  The chain kernel Kc(g,n) = bkern g n satisfies, pointwise in (u,v),
    Kc(g,n+1) - Kc(g+2,n) = dk(g,n),   dk(g,n+1) = inc(g,n) + dk(g+1,n)            (dk_step)
  and dk has a closed form in three regions (u < v):
    (a) n <= u:            dk = x_{v+g+1} W(u+g+2, n+1) - x_{u+g+1} W(v+g+2, n+1)     (dk_a)
    (b) n = u+1+f <= v:    dk = x_{v+g+1} W(u+g+2f+4, u+1) - x_{u+g+f+2} W(v+g+f+3, u+1)
    (c) v <= u+f:          dk = 0                                                    (dk_bc)
  where W(i,m) = x_i + x_{i+2} + ... (m terms). Each nonzero form is a sum of
    F_k(P,Q) = x_{P+k} x_Q - x_P x_{Q+k} = sum_{r} T(P+1+r, Q+k-r) >= 0   (P <= Q, fk_nn),
  so dk >= 0 and Kc >= 0 (bk_nn). With CBMEven.cbm_even_of_kern and ReduceCBM.a_of_cbm:
  cbm_even (CB-M at N = 2Q+2) and a_odd ((A) at n = 2Q+1). Lean 4 core only, no axioms.
-/
import ym.CBMEven
import ym.RhoCD

namespace CBMKern

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R)

section
variable (X : List R)

/-- W(i,m) = x_i + x_{i+2} + ... (m terms) -/
abbrev W (i m : Nat) : R := RhoCD.Wn K (co K X) i m

/-! ### window evaluations -/

theorem tm_zero : ∀ (u d k : Nat), CBMEven.wtm K X (u + d + 1) k u = K.zero
  | 0, _, _ => rfl
  | u + 1, d, k => by
    rw [show u + 1 + d + 1 = u + d + 1 + 1 by lib_nat]
    exact tm_zero u d (k + 1)

theorem tm_ge (n k u : Nat) (h : n ≤ u) : CBMEven.wtm K X n k u = co K X (u + k) := by
  obtain ⟨d, hd⟩ := CBMEven.le_dest n u h
  subst hd
  rw [show n + d = d + n by lib_nat, CBMEven.tm_hi]

/-- untruncated window -/
theorem whw_hi : ∀ (n k u : Nat), n ≤ u + 1 → CBMEven.whw K X k n u = W K X (u + k) n
  | 0, _, _, _ => rfl
  | n + 1, k, u, h => by
    have h1 : n ≤ u := Nat.le_of_succ_le_succ h
    show K.add (CBMEven.whw K X (k + 2) n u) (CBMEven.wtm K X n k u) = _
    show _ = RhoCD.Wn K (co K X) (u + k) (n + 1)
    rw [whw_hi n (k + 2) u (Nat.le_succ_of_le h1), tm_ge K X n k u h1, RhoCD.wn_first]
    show K.add (RhoCD.Wn K (co K X) (u + k + 2) n) (co K X (u + k)) = K.add (co K X (u + k)) (RhoCD.Wn K (co K X) (u + k + 2) n)
    lib_ring

/-- truncation: the boxes below the point vanish -/
theorem whw_tr : ∀ (f k u : Nat), CBMEven.whw K X k (u + 1 + f) u = CBMEven.whw K X (k + f + f) (u + 1) u
  | 0, _, _ => rfl
  | f + 1, k, u => by
    show K.add (CBMEven.whw K X (k + 2) (u + 1 + f) u) (CBMEven.wtm K X (u + 1 + f) k u) = _
    rw [whw_tr f (k + 2) u, show u + 1 + f = u + f + 1 by lib_nat, tm_zero K X u f k,
      show k + 2 + f + f = k + (f + 1) + (f + 1) by lib_nat]
    lib_ring

/-! ### the positive building blocks -/

/-- F_k(P, P+m) = x_{P+k} x_{P+m} - x_P x_{P+m+k} -/
def fk (k P m : Nat) : R :=
  K.add (K.mul (co K X (P + k)) (co K X (P + m))) (K.neg (K.mul (co K X P) (co K X (P + m + k))))

/-- sum_{t<M} F_{k0+2t}(P, P+m) -/
def fs (M P m k0 : Nat) : R :=
  K.add (K.mul (co K X (P + m)) (W K X (P + k0) M)) (K.neg (K.mul (co K X P) (W K X (P + m + k0) M)))

theorem fs_step (M P m k0 : Nat) : fs K X (M + 1) P m k0 = K.add (fs K X M P m k0) (fk K X (k0 + M + M) P m) := by
  unfold fs fk
  show K.add (K.mul (co K X (P + m)) (K.add (W K X (P + k0) M) (co K X (P + k0 + M + M))))
      (K.neg (K.mul (co K X P) (K.add (W K X (P + m + k0) M) (co K X (P + m + k0 + M + M))))) = _
  rw [show P + (k0 + M + M) = P + k0 + M + M by lib_nat, show P + m + (k0 + M + M) = P + m + k0 + M + M by lib_nat]
  lib_ring

/-! ### the chain-kernel difference -/

def dk (g n u v : Nat) : R :=
  K.add (CBMEven.bkern K X g (n + 1) u v) (K.neg (CBMEven.bkern K X (g + 2) n u v))

def inc (g n u v : Nat) : R :=
  K.add (Lagrange.minor K (CBMEven.whw K X (g + 2) (n + 2)) (CBMEven.wtm K X (n + 1) (g + 1)) u v)
    (K.neg (Lagrange.minor K (CBMEven.whw K X (g + 3) (n + 1)) (CBMEven.wtm K X (n + 1) (g + 2)) u v))

theorem dk_step (g n u v : Nat) : dk K X g (n + 1) u v = K.add (inc K X g n u v) (dk K X (g + 1) n u v) := by
  have b1 : CBMEven.bkern K X g (n + 2) u v
      = K.add (Lagrange.minor K (CBMEven.whw K X (g + 2) (n + 2)) (CBMEven.whw K X (g + 1) (n + 2)) u v)
          (CBMEven.bkern K X (g + 1) (n + 1) u v) := rfl
  have b2 : CBMEven.bkern K X (g + 2) (n + 1) u v
      = K.add (Lagrange.minor K (CBMEven.whw K X (g + 4) (n + 1)) (CBMEven.whw K X (g + 3) (n + 1)) u v)
          (CBMEven.bkern K X (g + 3) n u v) := rfl
  have b3 : dk K X (g + 1) n u v
      = K.add (CBMEven.bkern K X (g + 1) (n + 1) u v) (K.neg (CBMEven.bkern K X (g + 3) n u v)) := rfl
  have w1 : ∀ w, CBMEven.whw K X (g + 2) (n + 2) w
      = K.add (CBMEven.whw K X (g + 4) (n + 1) w) (CBMEven.wtm K X (n + 1) (g + 2) w) := fun _ => rfl
  have w2 : ∀ w, CBMEven.whw K X (g + 1) (n + 2) w
      = K.add (CBMEven.whw K X (g + 3) (n + 1) w) (CBMEven.wtm K X (n + 1) (g + 1) w) := fun _ => rfl
  show K.add (CBMEven.bkern K X g (n + 2) u v) (K.neg (CBMEven.bkern K X (g + 2) (n + 1) u v)) = _
  rw [b1, b2, b3]
  unfold inc Lagrange.minor
  rw [w1 u, w1 v, w2 u, w2 v]
  lib_ring

/-- region (a): n <= u <= v -/
theorem dk_a : ∀ (n g u v : Nat), n ≤ u → u ≤ v →
    dk K X g n u v = K.add (K.mul (co K X (v + g + 1)) (W K X (u + g + 2) (n + 1)))
      (K.neg (K.mul (co K X (u + g + 1)) (W K X (v + g + 2) (n + 1))))
  | 0, g, u, v, _, _ => by
    show K.add (K.add (K.add (K.mul (K.add K.zero (co K X (u + g + 2))) (K.add K.zero (co K X (v + g + 1))))
        (K.neg (K.mul (K.add K.zero (co K X (v + g + 2))) (K.add K.zero (co K X (u + g + 1)))))) K.zero) (K.neg K.zero)
      = K.add (K.mul (co K X (v + g + 1)) (K.add K.zero (co K X (u + g + 2))))
          (K.neg (K.mul (co K X (u + g + 1)) (K.add K.zero (co K X (v + g + 2)))))
    lib_ring
  | n + 1, g, u, v, hu, huv => by
    have hv : n + 1 ≤ v := Nat.le_trans hu huv
    rw [dk_step, dk_a n (g + 1) u v (Nat.le_of_succ_le hu) huv]
    unfold inc Lagrange.minor
    rw [whw_hi K X (n + 2) (g + 2) u (Nat.succ_le_succ hu), whw_hi K X (n + 2) (g + 2) v (Nat.succ_le_succ hv),
      whw_hi K X (n + 1) (g + 3) u (Nat.le_succ_of_le hu), whw_hi K X (n + 1) (g + 3) v (Nat.le_succ_of_le hv),
      tm_ge K X (n + 1) (g + 1) u hu, tm_ge K X (n + 1) (g + 1) v hv,
      tm_ge K X (n + 1) (g + 2) u hu, tm_ge K X (n + 1) (g + 2) v hv]
    show K.add (K.add (K.add (K.mul (W K X (u + g + 2) (n + 2)) (co K X (v + g + 1)))
          (K.neg (K.mul (W K X (v + g + 2) (n + 2)) (co K X (u + g + 1)))))
        (K.neg (K.add (K.mul (W K X (u + g + 3) (n + 1)) (co K X (v + g + 2)))
          (K.neg (K.mul (W K X (v + g + 3) (n + 1)) (co K X (u + g + 2)))))))
      (K.add (K.mul (co K X (v + g + 2)) (W K X (u + g + 3) (n + 1)))
        (K.neg (K.mul (co K X (u + g + 2)) (W K X (v + g + 3) (n + 1)))))
      = K.add (K.mul (co K X (v + g + 1)) (W K X (u + g + 2) (n + 2)))
          (K.neg (K.mul (co K X (u + g + 1)) (W K X (v + g + 2) (n + 2))))
    lib_ring

/-- regions (b) and (c): u < n = u+1+f -/
theorem dk_bc : ∀ (f g u v : Nat), u < v →
    (u + 1 + f ≤ v → dk K X g (u + 1 + f) u v
      = K.add (K.mul (co K X (v + g + 1)) (W K X (u + g + f + f + 4) (u + 1)))
          (K.neg (K.mul (co K X (u + g + f + 2)) (W K X (v + g + f + 3) (u + 1))))) ∧
    (v ≤ u + f → dk K X g (u + 1 + f) u v = K.zero)
  | 0, g, u, v, huv => by
    constructor
    · intro _
      show dk K X g (u + 1) u v = _
      rw [dk_step, dk_a K X u (g + 1) u v (Nat.le_refl u) (Nat.le_of_lt huv)]
      unfold inc Lagrange.minor
      have b1 : CBMEven.whw K X (g + 2) (u + 2) u = W K X (u + g + 4) (u + 1) :=
        (whw_tr K X 1 (g + 2) u).trans (whw_hi K X (u + 1) (g + 2 + 1 + 1) u (Nat.le_refl _))
      rw [b1, whw_hi K X (u + 2) (g + 2) v (Nat.succ_le_succ huv),
        whw_hi K X (u + 1) (g + 3) u (Nat.le_refl _), whw_hi K X (u + 1) (g + 3) v (Nat.succ_le_succ (Nat.le_of_lt huv)),
        tm_ge K X (u + 1) (g + 1) v huv, tm_ge K X (u + 1) (g + 2) v huv,
        show CBMEven.wtm K X (u + 1) (g + 1) u = K.zero from tm_zero K X u 0 (g + 1),
        show CBMEven.wtm K X (u + 1) (g + 2) u = K.zero from tm_zero K X u 0 (g + 2)]
      show K.add (K.add (K.add (K.mul (W K X (u + g + 4) (u + 1)) (co K X (v + g + 1)))
            (K.neg (K.mul (W K X (v + g + 2) (u + 2)) K.zero)))
          (K.neg (K.add (K.mul (W K X (u + g + 3) (u + 1)) (co K X (v + g + 2)))
            (K.neg (K.mul (W K X (v + g + 3) (u + 1)) K.zero)))))
        (K.add (K.mul (co K X (v + g + 2)) (W K X (u + g + 3) (u + 1)))
          (K.neg (K.mul (co K X (u + g + 2)) (W K X (v + g + 3) (u + 1)))))
        = K.add (K.mul (co K X (v + g + 1)) (W K X (u + g + 4) (u + 1)))
            (K.neg (K.mul (co K X (u + g + 2)) (W K X (v + g + 3) (u + 1))))
      lib_ring
    · intro h
      exact absurd (Nat.lt_of_lt_of_le huv h) (Nat.lt_irrefl u)
  | f + 1, g, u, v, huv => by
    have ih := dk_bc f (g + 1) u v huv
    have st : dk K X g (u + 1 + (f + 1)) u v = K.add (inc K X g (u + 1 + f) u v) (dk K X (g + 1) (u + 1 + f) u v) :=
      dk_step K X g (u + 1 + f) u v
    have b1 : CBMEven.whw K X (g + 2) (u + 1 + f + 2) u = W K X (u + g + f + f + 6) (u + 1) := by
      rw [show u + g + f + f + 6 = u + (g + 2 + (f + 2) + (f + 2)) by lib_nat]
      exact (whw_tr K X (f + 2) (g + 2) u).trans (whw_hi K X (u + 1) _ u (Nat.le_refl _))
    have b3 : CBMEven.whw K X (g + 3) (u + 1 + f + 1) u = W K X (u + g + f + f + 5) (u + 1) := by
      rw [show u + g + f + f + 5 = u + (g + 3 + (f + 1) + (f + 1)) by lib_nat]
      exact (whw_tr K X (f + 1) (g + 3) u).trans (whw_hi K X (u + 1) _ u (Nat.le_refl _))
    have z1 : CBMEven.wtm K X (u + 1 + f + 1) (g + 1) u = K.zero := by
      rw [show u + 1 + f + 1 = u + (f + 1) + 1 by lib_nat]; exact tm_zero K X u (f + 1) (g + 1)
    have z2 : CBMEven.wtm K X (u + 1 + f + 1) (g + 2) u = K.zero := by
      rw [show u + 1 + f + 1 = u + (f + 1) + 1 by lib_nat]; exact tm_zero K X u (f + 1) (g + 2)
    constructor
    · intro h
      have h' : u + 1 + f + 1 ≤ v := h
      have ihc : dk K X (g + 1) (u + 1 + f) u v
          = K.add (K.mul (co K X (v + g + 2)) (W K X (u + g + f + f + 5) (u + 1)))
              (K.neg (K.mul (co K X (u + g + f + 3)) (W K X (v + g + f + 4) (u + 1)))) := by
        rw [show u + g + f + f + 5 = u + (g + 1) + f + f + 4 by lib_nat,
          show u + g + f + 3 = u + (g + 1) + f + 2 by lib_nat, show v + g + f + 4 = v + (g + 1) + f + 3 by lib_nat]
        exact ih.1 (Nat.le_of_succ_le h')
      rw [st, ihc]
      unfold inc Lagrange.minor
      rw [b1, b3, z1, z2, whw_hi K X (u + 1 + f + 2) (g + 2) v (Nat.succ_le_succ h'),
        whw_hi K X (u + 1 + f + 1) (g + 3) v (Nat.le_succ_of_le h'),
        tm_ge K X (u + 1 + f + 1) (g + 1) v h', tm_ge K X (u + 1 + f + 1) (g + 2) v h',
        show u + g + (f + 1) + (f + 1) + 4 = u + g + f + f + 6 by lib_nat,
        show u + g + (f + 1) + 2 = u + g + f + 3 by lib_nat, show v + g + (f + 1) + 3 = v + g + f + 4 by lib_nat]
      show K.add (K.add (K.add (K.mul (W K X (u + g + f + f + 6) (u + 1)) (co K X (v + g + 1)))
            (K.neg (K.mul (W K X (v + (g + 2)) (u + 1 + f + 2)) K.zero)))
          (K.neg (K.add (K.mul (W K X (u + g + f + f + 5) (u + 1)) (co K X (v + g + 2)))
            (K.neg (K.mul (W K X (v + (g + 3)) (u + 1 + f + 1)) K.zero)))))
        (K.add (K.mul (co K X (v + g + 2)) (W K X (u + g + f + f + 5) (u + 1)))
          (K.neg (K.mul (co K X (u + g + f + 3)) (W K X (v + g + f + 4) (u + 1)))))
        = K.add (K.mul (co K X (v + g + 1)) (W K X (u + g + f + f + 6) (u + 1)))
            (K.neg (K.mul (co K X (u + g + f + 3)) (W K X (v + g + f + 4) (u + 1))))
      lib_ring
    · intro h
      obtain ⟨d, hd⟩ := CBMEven.le_dest v (u + (f + 1)) h
      have hz : u + 1 + f + 1 = v + d + 1 := by rw [← hd]; lib_nat
      have t1 : CBMEven.wtm K X (u + 1 + f + 1) (g + 1) v = K.zero := by rw [hz]; exact tm_zero K X v d (g + 1)
      have t2 : CBMEven.wtm K X (u + 1 + f + 1) (g + 2) v = K.zero := by rw [hz]; exact tm_zero K X v d (g + 2)
      rw [st]
      unfold inc Lagrange.minor
      rw [z1, z2, t1, t2]
      cases Nat.lt_or_ge v (u + 1 + f) with
      | inl hlt =>
        have hlt' : v < u + f + 1 := by rw [show u + f + 1 = u + 1 + f by lib_nat]; exact hlt
        rw [ih.2 (Nat.le_of_lt_succ hlt')]
        lib_ring
      | inr hge =>
        have e1 := ih.1 hge
        obtain ⟨d', hd'⟩ := CBMEven.le_dest _ _ hge
        cases d' with
        | zero =>
          have hv : v = u + 1 + f := hd'
          rw [e1, hv, show u + 1 + f + (g + 1) + 1 = u + (g + 1) + f + 2 by lib_nat,
            show u + 1 + f + (g + 1) + f + 3 = u + (g + 1) + f + f + 4 by lib_nat]
          lib_ring
        | succ d'' =>
          have c1 := h
          rw [hd'] at c1
          have c2 : u + (f + 1) < u + 1 + f + (d'' + 1) := by
            rw [show u + 1 + f + (d'' + 1) = u + (f + 1) + d'' + 1 by lib_nat]
            exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
          exact absurd (Nat.lt_of_lt_of_le c2 c1) (Nat.lt_irrefl _)

end

/-! ### positivity -/

variable (O : ORing K)

theorem fk_nn (X : List R) (hg : L1Full.Good K O X) : ∀ (k P m : Nat), O.le K.zero (fk K X k P m)
  | 0, P, m => by
    refine TripleE.le_of_eq' K O _ _ ?_
    show K.zero = K.add (K.mul (co K X P) (co K X (P + m))) (K.neg (K.mul (co K X P) (co K X (P + m))))
    lib_ring
  | k + 1, P, 0 => by
    refine TripleE.le_of_eq' K O _ _ ?_
    show K.zero = K.add (K.mul (co K X (P + (k + 1))) (co K X P)) (K.neg (K.mul (co K X P) (co K X (P + (k + 1)))))
    lib_ring
  | k + 1, P, m + 1 => by
    have e : fk K X (k + 1) P (m + 1) = K.add (VGoodTail.tt K X (P + 1) (P + 1 + (m + k) + 1)) (fk K X k (P + 1) m) := by
      unfold fk VGoodTail.tt
      show _ = K.add (K.add (K.mul (co K X (P + 1)) (co K X (P + 1 + (m + k))))
          (K.neg (K.mul (co K X P) (co K X (P + 1 + (m + k) + 1))))) _
      rw [show P + (k + 1) = P + 1 + k by lib_nat, show P + (m + 1) = P + 1 + m by lib_nat,
        show P + 1 + m + (k + 1) = P + 1 + (m + k) + 1 by lib_nat, show P + 1 + m + k = P + 1 + (m + k) by lib_nat]
      lib_ring
    rw [e]
    exact TopLC.add_nn K O _ _ (VGoodTail.tail_nn K O X hg (P + 1) (m + k)) (fk_nn X hg k (P + 1) m)

theorem fs_nn (X : List R) (hg : L1Full.Good K O X) : ∀ (M P m k0 : Nat), O.le K.zero (fs K X M P m k0)
  | 0, P, m, k0 => by
    refine TripleE.le_of_eq' K O _ _ ?_
    show K.zero = K.add (K.mul (co K X (P + m)) K.zero) (K.neg (K.mul (co K X P) K.zero))
    lib_ring
  | M + 1, P, m, k0 => by
    rw [fs_step]
    exact TopLC.add_nn K O _ _ (fs_nn X hg M P m k0) (fk_nn K O X hg (k0 + M + M) P m)

/-- flexible form of fs_nn -/
theorem fs_nn2 (X : List R) (hg : L1Full.Good K O X) (M P m k0 i1 i2 i3 : Nat)
    (h1 : i1 = P + m) (h2 : i2 = P + k0) (h3 : i3 = P + m + k0) :
    O.le K.zero (K.add (K.mul (co K X i1) (W K X i2 M)) (K.neg (K.mul (co K X P) (W K X i3 M)))) := by
  rw [h1, h2, h3]
  exact fs_nn K O X hg M P m k0

theorem dk_nn (X : List R) (hg : L1Full.Good K O X) (n g u m : Nat) : O.le K.zero (dk K X g n u (u + m + 1)) := by
  have huv : u < u + m + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  cases Nat.lt_or_ge u n with
  | inr hu =>
    rw [dk_a K X n g u (u + m + 1) hu (Nat.le_of_lt huv)]
    exact fs_nn2 K O X hg (n + 1) (u + g + 1) (m + 1) 1 _ _ _ (by lib_nat) (by lib_nat) (by lib_nat)
  | inl hlt =>
    obtain ⟨f, hf⟩ := CBM2.lt_dest u n hlt
    rw [hf, show u + f + 1 = u + 1 + f by lib_nat]
    have hb := dk_bc K X f g u (u + m + 1) huv
    cases Nat.lt_or_ge (u + m + 1) (u + 1 + f) with
    | inl hv =>
      have hv' : u + m + 1 < u + f + 1 := by rw [show u + f + 1 = u + 1 + f by lib_nat]; exact hv
      rw [hb.2 (Nat.le_of_lt_succ hv')]
      exact O.le_refl _
    | inr hv =>
      rw [hb.1 hv]
      obtain ⟨d, hd⟩ := CBMEven.le_dest _ _ hv
      rw [hd]
      exact fs_nn2 K O X hg (u + 1) (u + g + f + 2) d (f + 2) _ _ _ (by lib_nat) (by lib_nat) (by lib_nat)

/-- **the box-chain kernel is nonnegative** -/
theorem bk_nn (X : List R) (hg : L1Full.Good K O X) :
    ∀ (n g u m : Nat), O.le K.zero (CBMEven.bkern K X g n u (u + m + 1))
  | 0, _, _, _ => O.le_refl _
  | n + 1, g, u, m => by
    have e : CBMEven.bkern K X g (n + 1) u (u + m + 1)
        = K.add (dk K X g n u (u + m + 1)) (CBMEven.bkern K X (g + 2) n u (u + m + 1)) := by
      unfold dk; lib_ring
    rw [e]
    exact TopLC.add_nn K O _ _ (dk_nn K O X hg n g u m) (bk_nn X hg n (g + 2) u m)

/-- **CB-M at every even N = 2Q+2, every v-good list of every length** -/
theorem cbm_even (X : List R) (hg : L1Full.Good K O X) (Q : Nat) :
    O.le (K.mul (ReduceCBM.Mt K (Q + 1) 0 X) (ReduceCBM.Mt K (Q + 1) 0 X))
      (LibRing.sub K (K.mul (cgc K X X (Q + 1 + (Q + 1))) (cgc K X X (Q + 1 + (Q + 1))))
        (K.mul (cgc K X X (Q + Q + 1)) (cgc K X X (Q + 1 + (Q + 1) + 1)))) :=
  CBMEven.cbm_even_of_kern K O X hg Q (fun i m => bk_nn K O X hg (Q + 1) 0 i m)

/-- **(A) at every odd index n = 2Q+1**, every v-good list of every length -/
theorem a_odd (X : List R) (hg : L1Full.Good K O X) (Q : Nat) :
    O.le (K.mul (LibRing.castN K ((Q + Q + 1 + 2) * (Q + Q + 1 + 2))) (K.mul (cgc K X X (Q + Q + 1)) (cgc K X X (Q + Q + 1 + 2))))
      (K.mul (LibRing.castN K ((Q + Q + 1 + 1) * (Q + Q + 1 + 3))) (K.mul (cgc K X X (Q + Q + 1 + 1)) (cgc K X X (Q + Q + 1 + 1)))) := by
  have h := cbm_even K O X hg Q
  rw [show Q + 1 + (Q + 1) = Q + Q + 1 + 1 by lib_nat] at h
  exact ReduceCBM.a_of_cbm K O X hg (Q + Q + 1) (Q + 1) 0 (by decide) (by lib_nat) h

end CBMKern

#print axioms CBMKern.tm_zero
#print axioms CBMKern.tm_ge
#print axioms CBMKern.whw_hi
#print axioms CBMKern.whw_tr
#print axioms CBMKern.fs_step
#print axioms CBMKern.dk_step
#print axioms CBMKern.dk_a
#print axioms CBMKern.dk_bc
#print axioms CBMKern.fk_nn
#print axioms CBMKern.fs_nn
#print axioms CBMKern.fs_nn2
#print axioms CBMKern.dk_nn
#print axioms CBMKern.bk_nn
#print axioms CBMKern.cbm_even
#print axioms CBMKern.a_odd
