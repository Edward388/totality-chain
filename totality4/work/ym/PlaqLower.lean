/-
  ym/PlaqLower — T45, cycle 23 (ℤ₂, any dimension, any finite lattice): ⟨U_p⟩ ≥ tanh β.

  For a plaquette p (a monomial with some odd entry) and any further plaquettes Q, with weights 1 + t U_q, 0 ≤ t ≤ 1,
  in an ordered ring with 1 ≠ 0:
    one_le_two_pow, Z_ge_one   Z ≥ 2^L ≥ 1, so Z ≠ 0
    base                       t · Z([p]) = N_p([p])            (exact: ⟨U_p⟩ = t when p is the only plaquette)
    step                       adding a plaquette keeps t · Z ≤ N_p  (GKS II, GKS2.monotone_plaquette)
    plaquette_lower            t · Z(Q ++ [p]) ≤ N_p(Q ++ [p]),  i.e. ⟨U_p⟩ ≥ t
  The bound is uniform in the volume and the dimension: the strong-coupling series of ⟨U_p⟩ starts at t and every
  further plaquette can only raise it. With WilsonBound: t ≤ ⟨U_p⟩ ≤ 1.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.WilsonBound
import ym.GKS2

namespace PlaqLower

open YMChain LinkIntegral GKS StrongZ2 WilsonBound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def mapE (t : R) (P : List (List Nat)) : List (List Nat × R × R) := P.map (fun q => (q, K.one, t))

theorem prodQ'_mapE (t : R) (c : List Bool) : ∀ P : List (List Nat), prodQ' K (mapE K t P) c = prodQ K K.one t P c
  | [] => rfl
  | q :: P => by
    show K.mul (K.add K.one (K.mul t (mono K q c))) (prodQ' K (mapE K t P) c) = _
    rw [prodQ'_mapE t c P]
    rfl

theorem mem_mapE (t : R) (x : List Nat × R × R) : ∀ P : List (List Nat), memL x (mapE K t P) →
    ∃ q, memL q P ∧ x = (q, K.one, t)
  | [], h => False.elim h
  | q :: P, h => by
    cases h with
    | inl e => exact ⟨q, Or.inl rfl, e⟩
    | inr e =>
      match mem_mapE t x P e with
      | ⟨r, hr, er⟩ => exact ⟨r, Or.inr hr, er⟩

theorem two_ge_one (h1 : O.le K.zero K.one) : O.le K.one (two K) := by
  have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1
  rw [DetChain.add_zero'] at this
  exact this

theorem one_le_mul (h1 : O.le K.zero K.one) (x y : R) (hx : O.le K.one x) (hy : O.le K.one y) :
    O.le K.one (K.mul x y) := by
  have hy0 : O.le K.zero y := O.le_trans _ _ _ h1 hy
  have := O.mul_le_mul_right _ _ _ hx hy0
  rw [K.one_mul] at this
  exact O.le_trans _ _ _ hy this

theorem one_le_two_pow (h1 : O.le K.zero K.one) : ∀ L, O.le K.one (pwR K (two K) L)
  | 0 => O.le_refl _
  | L + 1 => one_le_mul K O h1 _ _ (one_le_two_pow h1 L) (two_ge_one K O h1)

theorem Z_ge_one (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (L : Nat) (P : List (List Nat))
    (hP : ∀ q, memL q P → q.length = L) : O.le K.one (N K t L (zl L) P) := by
  have e0 := N_eq K t P (zl L) (fun q hq => (hP q hq).trans (len_zl L).symm)
  rw [len_zl] at e0
  rw [e0]
  have hG0 : O.le K.one (G K t (zl L) P) := by
    have := G_ge_nil K O h1 t ht P (zl L)
    have e1 : G K t (zl L) [] = K.one := by
      show (if evenAll (zl L) = true then K.one else K.zero) = K.one
      rw [even_zl]; rfl
    rw [e1] at this
    exact this
  exact one_le_mul K O h1 _ _ (one_le_two_pow K O h1 L) hG0

theorem parity_double : ∀ a, parity (a + a) = true
  | 0 => rfl
  | a + 1 => by
    show parity (Nat.succ (a + 1 + a)) = true
    rw [Nat.succ_add]
    show (!(!(parity (a + a)))) = true
    rw [parity_double a]
    rfl

theorem even_double : ∀ p : List Nat, evenAll (zadd p p) = true
  | [] => rfl
  | a :: p => by
    show (parity (a + a) && evenAll (zadd p p)) = true
    rw [parity_double, even_double p]
    rfl

theorem zadd_zl_left : ∀ p : List Nat, zadd (zl p.length) p = p
  | [] => rfl
  | a :: p => by
    show (0 + a) :: zadd (zl p.length) p = a :: p
    rw [Nat.zero_add, zadd_zl_left p]

/-- **Base**: with p the only plaquette, `t · Z = N_p`. -/
theorem base (t : R) (p : List Nat) (hodd : evenAll p = false) :
    K.mul t (N K t p.length (zl p.length) [p]) = N K t p.length p [p] := by
  have eN := N_eq K t [p] p (fun q hq => by
    cases hq with
    | inl e => rw [e]
    | inr e => exact False.elim e)
  have eZ := N_eq K t [p] (zl p.length) (fun q hq => by
    cases hq with
    | inl e => rw [e, len_zl]
    | inr e => exact False.elim e)
  rw [len_zl] at eZ
  rw [eN, eZ]
  show K.mul t (K.mul (pwR K (two K) p.length) (K.add (G K t (zl p.length) []) (K.mul t (G K t (zadd (zl p.length) p) []))))
    = K.mul (pwR K (two K) p.length) (K.add (G K t p []) (K.mul t (G K t (zadd p p) [])))
  rw [zadd_zl_left]
  show K.mul t (K.mul (pwR K (two K) p.length) (K.add (if evenAll (zl p.length) = true then K.one else K.zero)
      (K.mul t (if evenAll p = true then K.one else K.zero))))
    = K.mul (pwR K (two K) p.length) (K.add (if evenAll p = true then K.one else K.zero)
      (K.mul t (if evenAll (zadd p p) = true then K.one else K.zero)))
  rw [even_zl, hodd, even_double]
  show K.mul t (K.mul (pwR K (two K) p.length) (K.add K.one (K.mul t K.zero)))
    = K.mul (pwR K (two K) p.length) (K.add K.zero (K.mul t K.one))
  rw [DetChain.mul_zero, DetChain.add_zero', K.zero_add, K.mul_comm t K.one, K.one_mul, K.mul_comm (pwR K (two K) p.length) K.one,
    K.one_mul, K.mul_comm]

/-- **Step**: GKS II keeps `t Z ≤ N_p` when a plaquette is added. -/
theorem step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (p q : List Nat) (hp : p.length = L) (hq : q.length = L) (P : List (List Nat))
    (hP : ∀ r, memL r P → r.length = L)
    (ih : O.le (K.mul t (N K t L (zl L) P)) (N K t L p P)) :
    O.le (K.mul t (N K t L (zl L) (q :: P))) (N K t L p (q :: P)) := by
  have hPE : ∀ x, memL x (mapE K t P) → x.1.length = L ∧ O.le K.zero x.2.2 ∧ O.le x.2.2 x.2.1 := fun x hx =>
    match mem_mapE K t x P hx with
    | ⟨r, hr, er⟩ => by rw [er]; exact ⟨hP r hr, ht0, ht1⟩
  have m := GKS2.monotone_plaquette K O h1 L (mapE K t P) hPE p q hp hq K.one t ht0
  -- identify the four sums
  have eN : sumK K (fun c => K.mul (mono K p c) (prodQ' K (mapE K t P) c)) (bools L) = N K t L p P :=
    sumK_ext K _ _ (fun c => by rw [prodQ'_mapE]) _
  have eZ : sumK K (prodQ' K (mapE K t P)) (bools L) = N K t L (zl L) P :=
    sumK_ext K _ _ (fun c => by rw [prodQ'_mapE, mono_zl K L c, K.one_mul]) _
  have eN' : sumK K (fun c => K.mul (K.mul (mono K p c) (prodQ' K (mapE K t P) c)) (K.add K.one (K.mul t (mono K q c)))) (bools L)
      = N K t L p (q :: P) :=
    sumK_ext K _ _ (fun c => by
      rw [prodQ'_mapE, K.mul_assoc, K.mul_comm (prodQ K K.one t P c)]; rfl) _
  have eZ' : sumK K (fun c => K.mul (prodQ' K (mapE K t P) c) (K.add K.one (K.mul t (mono K q c)))) (bools L)
      = N K t L (zl L) (q :: P) :=
    sumK_ext K _ _ (fun c => by
      rw [prodQ'_mapE, mono_zl K L c, K.one_mul, K.mul_comm]; rfl) _
  rw [eN, eZ, eN', eZ'] at m
  -- t Z Z' ≤ N Z' ≤ N' Z
  have Z1 := Z_ge_one K O h1 t ht0 L P hP
  have Z1' := Z_ge_one K O h1 t ht0 L (q :: P) (fun r hr => by
    cases hr with
    | inl e => rw [e]; exact hq
    | inr e => exact hP r e)
  have Z0 : O.le K.zero (N K t L (zl L) P) := O.le_trans _ _ _ h1 Z1
  have Z0' : O.le K.zero (N K t L (zl L) (q :: P)) := O.le_trans _ _ _ h1 Z1'
  have a1 := O.mul_le_mul_right _ _ _ ih Z0'
  have a2 := O.le_trans _ _ _ a1 m
  have e : K.mul (K.mul t (N K t L (zl L) P)) (N K t L (zl L) (q :: P))
      = K.mul (K.mul t (N K t L (zl L) (q :: P))) (N K t L (zl L) P) := by
    rw [K.mul_assoc, K.mul_comm (N K t L (zl L) P), ← K.mul_assoc]
  rw [e] at a2
  have Zne : N K t L (zl L) P ≠ K.zero := fun hz => by
    rw [hz] at Z1
    exact h10 (O.le_antisymm _ _ Z1 h1)
  exact O.pos_cancel _ _ _ Z0 Zne a2

/-- **⟨U_p⟩ ≥ tanh β** on every finite ℤ₂ lattice in every dimension. -/
theorem plaquette_lower (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht1 : O.le t K.one) (p : List Nat) (hodd : evenAll p = false) :
    ∀ Q : List (List Nat), (∀ r, memL r Q → r.length = p.length) →
      O.le (K.mul t (N K t p.length (zl p.length) (Q ++ [p]))) (N K t p.length p (Q ++ [p]))
  | [], _ => by
    show O.le (K.mul t (N K t p.length (zl p.length) [p])) (N K t p.length p [p])
    rw [base K t p hodd]
    exact O.le_refl _
  | q :: Q, hQ =>
    step K O h1 h10 t ht0 ht1 p.length p q rfl (hQ q (Or.inl rfl)) (Q ++ [p])
      (fun r hr => mem_app_len r Q hr (fun r' hr' => hQ r' (Or.inr hr')))
      (plaquette_lower h1 h10 t ht0 ht1 p hodd Q (fun r hr => hQ r (Or.inr hr)))
where
  mem_app_len (r : List Nat) : ∀ Q : List (List Nat), memL r (Q ++ [p]) → (∀ r', memL r' Q → r'.length = p.length) →
      r.length = p.length
    | [], h, _ => by
      cases h with
      | inl e => rw [e]
      | inr e => exact False.elim e
    | r0 :: Q, h, hQ => by
      cases h with
      | inl e => rw [e]; exact hQ r0 (Or.inl rfl)
      | inr e => exact mem_app_len r Q e (fun r' hr' => hQ r' (Or.inr hr'))

end PlaqLower

#print axioms PlaqLower.prodQ'_mapE
#print axioms PlaqLower.mem_mapE
#print axioms PlaqLower.two_ge_one
#print axioms PlaqLower.one_le_mul
#print axioms PlaqLower.one_le_two_pow
#print axioms PlaqLower.Z_ge_one
#print axioms PlaqLower.parity_double
#print axioms PlaqLower.even_double
#print axioms PlaqLower.zadd_zl_left
#print axioms PlaqLower.base
#print axioms PlaqLower.step
#print axioms PlaqLower.plaquette_lower
