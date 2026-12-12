/-
  ym/MigdalCone — T45, b1q step 6: one 4D Migdal step maps the positive cone into a cone of higher decay.

  Weights are character-coefficient lists A = [A_0, A_1, …] (A_n = d_n × normalised coefficient), normalised A_0 = 1.
  Cone(r): 0 ≤ A_n ≤ (n+1) r^{4n} (Bd from ym/ConeBound).
    lmap, bd_of_fun   a list built from a function lies in the cone when each value does
    c0_ge_one         the product of two normalised positive weights has c_0 ≥ 1
    norm_prod_cone    A, B ∈ Cone(r) normalised, r ≤ ¼, s⁴ ≥ 4 r³  ⇒  normalise(A·B) ∈ Cone(s), first entry 1
    dec_cone          decimation A_n ↦ A_n⁴/d_n³ (normalised coefficient to the 4th power) maps Cone(s) into Cone(s⁴)
    mk_cone           one 4D Migdal step (two squarings = bond moving by 4, then decimation) maps Cone(r) into
                      Cone(r₂⁴) whenever r₁⁴ ≥ 4r³, r₂⁴ ≥ 4r₁³ and r, r₁ ≤ ¼; with r₂⁴ ≤ r the cone is invariant
                      (r₂^{16} ≈ 4⁷ r⁹: for small r the rate improves from r to ≈ (4⁷ r⁹)^{1/4}).
    mk_invariant      explicit: r = 2⁻⁸, r₁ = 2⁻⁵, r₂ = 2⁻³: one step maps Cone(2⁻⁸) into Cone(2⁻¹²) ⊆ Cone(2⁻⁸)
    mk_forever        hence every number of 4D Migdal steps stays in Cone(2⁻⁸) (mk_head keeps the leading 1)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ConeBound

namespace MigdalCone

open YMChain LinkIntegral SU2Haar SU2Char Fusion ConeBound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def lmap (f : Nat → R) : Nat → Nat → List R
  | _, 0 => []
  | m, L + 1 => f m :: lmap f (m + 1) L

theorem len_lmap (f : Nat → R) : ∀ m L, (lmap f m L).length = L
  | _, 0 => rfl
  | m, L + 1 => congrArg Nat.succ (len_lmap f (m + 1) L)

theorem bd_of_fun (r : R) (f : Nat → R)
    (h : ∀ i, O.le K.zero (f i) ∧ O.le (f i) (K.mul (cN K (i + 1)) (pwR K r (4 * i)))) :
    ∀ m L, Bd K O r m (lmap f m L)
  | _, 0 => trivial
  | m, L + 1 => ⟨h m, bd_of_fun r f h (m + 1) L⟩

/-- product coefficient c_n(A·B) = Σ_{j,k} A_j B_k cg(j,k,n) -/
def cgc (a b : List R) (n : Nat) : R := dot K 0 a (fun j => dot K 0 b (fun k => cN K (cg j k n)))

theorem dot_head_le (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) (c : R) (a : List R) (m : Nat)
    (ha : ∀ x, memL x a → O.le K.zero x) : O.le (K.mul c (f m)) (dot K m (c :: a) f) := by
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul c (f m))) (dot_nn K O f hf (m + 1) a ha)
  rw [DetChain.add_zero'] at this; exact this

/-- **c₀ ≥ 1** for normalised positive weights. -/
theorem c0_ge_one (h1 : O.le K.zero K.one) (a b : List R) (ha : ∀ x, memL x a → O.le K.zero x)
    (hb : ∀ x, memL x b → O.le K.zero x) : O.le K.one (cgc K (K.one :: a) (K.one :: b) 0) := by
  have cgnn : ∀ j k, O.le K.zero (cN K (cg j k 0)) := fun j k => SU2CharExp.cN_nn K O h1 _
  have inner : ∀ j, O.le K.zero (dot K 0 (K.one :: b) (fun k => cN K (cg j k 0))) := fun j =>
    dot_nn K O _ (cgnn j) 0 _ (fun x hx => by cases hx with | inl e => rw [e]; exact h1 | inr h => exact hb x h)
  have o := dot_head_le K O _ inner K.one a 0 ha
  have i0 := dot_head_le K O _ (cgnn 0) K.one b 0 hb
  have e : cN K (cg 0 0 0) = K.one := SU2CharExp.cN_one K
  rw [e, K.one_mul] at i0
  rw [K.one_mul] at o
  exact O.le_trans _ _ _ i0 o

/-- normalised product, truncated to length L -/
def nprod (a b : List R) (L : Nat) : List R :=
  lmap (fun n => K.mul (cgc K a b n) (F.inv (cgc K a b 0))) 0 L

def four : R := K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)

theorem four_ge_one (h1 : O.le K.zero K.one) : O.le K.one (four K) := by
  have t0 : O.le K.zero (SU2Strong4D.two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have t1 : O.le K.one (SU2Strong4D.two K) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1; rw [DetChain.add_zero'] at this; exact this
  have := O.mul_le_mul_right _ _ _ t1 t0; rw [K.one_mul] at this; exact O.le_trans _ _ _ t1 this

theorem four_le_pow (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (m : Nat) :
    O.le (K.mul (four K) (pwR K x (m + 1))) (pwR K (K.mul (four K) x) (m + 1)) := by
  have q1 := four_ge_one K O h1
  have g := SU2Strong4D.pw_ge_one K O h1 (four K) q1 m
  have xm : O.le K.zero (K.mul (four K) (pwR K x (m + 1))) :=
    O.mul_nonneg _ _ (O.le_trans _ _ _ h1 q1) (AreaLower.pw_nn K O x hx h1 _)
  have := O.mul_le_mul_right _ _ _ g xm
  rw [K.one_mul] at this
  have e : K.mul (pwR K (four K) m) (K.mul (four K) (pwR K x (m + 1))) = pwR K (K.mul (four K) x) (m + 1) := by
    rw [GKS2.pwR_mul]; show _ = K.mul (K.mul (pwR K (four K) m) (four K)) _; lib_ring
  rw [e] at this; exact this

/-- **The normalised product of two cone weights lies in a cone of rate s, s⁴ ≥ 4r³.** -/
theorem norm_prod_cone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r s : R) (hr0 : O.le K.zero r)
    (hr : O.le (K.mul (four K) r) K.one) (hs0 : O.le K.zero s)
    (hs : O.le (K.mul (four K) (pwR K r 3)) (pwR K s 4))
    (a b : List R) (ha : Bd K O r 0 (K.one :: a)) (hb : Bd K O r 0 (K.one :: b)) (L : Nat) :
    Bd K O s 0 (nprod K O F (K.one :: a) (K.one :: b) L) := by
  have c0 := c0_ge_one K O h1 a b (fun x hx => Bd_nn K O r 0 _ ha x (Or.inr hx)) (fun x hx => Bd_nn K O r 0 _ hb x (Or.inr hx))
  have c0p : O.le K.zero (cgc K (K.one :: a) (K.one :: b) 0) := O.le_trans _ _ _ h1 c0
  have c0n := MigdalStrong.ne_of_one_le K O h1 h10 _ c0
  have ip := F.inv_pos _ c0p c0n
  have i1 := MigdalStrong.inv_le_one K O F h1 h10 _ c0
  apply bd_of_fun
  intro n
  have cn : O.le K.zero (cgc K (K.one :: a) (K.one :: b) n) :=
    dot_nn K O _ (fun j => dot_nn K O _ (fun k => SU2CharExp.cN_nn K O h1 _) 0 _ (Bd_nn K O r 0 _ hb)) 0 _ (Bd_nn K O r 0 _ ha)
  refine ⟨O.mul_nonneg _ _ cn ip, ?_⟩
  cases n with
  | zero =>
    rw [F.mul_inv _ c0n]
    show O.le K.one (K.mul (K.add K.one K.zero) K.one)
    rw [DetChain.add_zero', K.one_mul]; exact O.le_refl _
  | succ m =>
    -- c·c0⁻¹ ≤ c ≤ 4 r^{3(m+1)} ≤ (4r³)^{m+1} ≤ s^{4(m+1)} ≤ (m+2) s^{4(m+1)}
    have a1 : O.le (K.mul (cgc K (K.one :: a) (K.one :: b) (m + 1)) (F.inv (cgc K (K.one :: a) (K.one :: b) 0)))
        (cgc K (K.one :: a) (K.one :: b) (m + 1)) := by
      have := O.mul_le_mul_right _ _ _ i1 cn; rw [K.one_mul, K.mul_comm] at this; exact this
    have a2 := cone_product K O h1 r hr0 hr (m + 1) _ _ ha hb
    have a3 : O.le (K.mul (pwR K r (3 * (m + 1))) (four K)) (pwR K (pwR K s 4) (m + 1)) := by
      rw [← Migdal.pw_pw, K.mul_comm]
      exact O.le_trans _ _ _ (four_le_pow K O h1 _ (AreaLower.pw_nn K O r hr0 h1 3) m)
        (SU2Strong4D.pw_mono K O h1 _ _ (O.mul_nonneg _ _ (O.le_trans _ _ _ h1 (four_ge_one K O h1)) (AreaLower.pw_nn K O r hr0 h1 3)) hs (m + 1))
    have a4 : O.le (pwR K (pwR K s 4) (m + 1)) (K.mul (cN K (m + 1 + 1)) (pwR K s (4 * (m + 1)))) := by
      rw [Migdal.pw_pw]
      have g := SU2CharExp.cN_mono K O h1 1 (m + 2) (Nat.succ_le_succ (Nat.zero_le _))
      rw [SU2CharExp.cN_one] at g
      have := O.mul_le_mul_right _ _ _ g (AreaLower.pw_nn K O s hs0 h1 (4 * (m + 1)))
      rw [K.one_mul] at this; exact this
    exact O.le_trans _ _ _ a1 (O.le_trans _ _ _ a2 (O.le_trans _ _ _ a3 a4))

/-- decimation: normalised coefficient to the 4th power, A_n ↦ A_n⁴ / d_n³ -/
def decM : Nat → List R → List R
  | _, [] => []
  | m, c :: a => K.mul (pwR K c 4) (pwR K (F.inv (cN K (m + 1))) 3) :: decM (m + 1) a

/-- **Decimation maps Cone(s) into Cone(s⁴).** -/
theorem dec_cone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (s : R) (hs0 : O.le K.zero s) :
    ∀ (m : Nat) (a : List R), Bd K O s m a → Bd K O (pwR K s 4) m (decM K O F m a)
  | _, [], _ => trivial
  | m, c :: a, h => by
    refine ⟨?_, dec_cone h1 h10 s hs0 (m + 1) a h.2⟩
    have dpos := SU2CharExp.pos_of_ge_one K O h1 h10 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have ipos := F.inv_pos _ dpos.1 dpos.2
    refine ⟨O.mul_nonneg _ _ (AreaLower.pw_nn K O c h.1.1 h1 4) (AreaLower.pw_nn K O _ ipos h1 3), ?_⟩
    -- c⁴ ≤ (d s^{4m})⁴, times d⁻³
    have p := SU2Strong4D.pw_mono K O h1 c _ h.1.1 h.1.2 4
    have q := O.mul_le_mul_right _ _ _ p (AreaLower.pw_nn K O _ ipos h1 3)
    let d := cN K (m + 1)
    let i := F.inv d
    have e := F.mul_inv _ dpos.2
    have e1 : pwR K (K.mul d (pwR K s (4 * m))) 4 = K.mul (pwR K d 4) (pwR K (pwR K s (4 * m)) 4) := GKS2.pwR_mul K _ _ 4
    have e2 : pwR K (pwR K s (4 * m)) 4 = pwR K (pwR K s 4) (4 * m) := by
      rw [Migdal.pw_pw, Migdal.pw_pw, show 4 * m * 4 = 4 * (4 * m) by lib_nat]
    have e3 : K.mul (pwR K d 4) (pwR K i 3) = d := by
      have : K.mul (pwR K d 4) (pwR K i 3) = K.mul d (pwR K (K.mul d i) 3) := by
        show K.mul (K.mul (K.mul (K.mul (K.mul K.one d) d) d) d) (K.mul (K.mul (K.mul K.one i) i) i)
          = K.mul d (K.mul (K.mul (K.mul K.one (K.mul d i)) (K.mul d i)) (K.mul d i))
        lib_ring
      rw [this, e, SU2Strong4D.pw_one, K.mul_comm, K.one_mul]
    have eq : K.mul (pwR K (K.mul d (pwR K s (4 * m))) 4) (pwR K i 3) = K.mul d (pwR K (pwR K s 4) (4 * m)) := by
      rw [e1, e2]
      calc K.mul (K.mul (pwR K d 4) (pwR K (pwR K s 4) (4 * m))) (pwR K i 3)
          = K.mul (K.mul (pwR K d 4) (pwR K i 3)) (pwR K (pwR K s 4) (4 * m)) := by lib_ring
        _ = K.mul d (pwR K (pwR K s 4) (4 * m)) := by rw [e3]
    rw [eq] at q; exact q

theorem nprod_head (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b : List R)
    (ha : ∀ x, memL x a → O.le K.zero x) (hb : ∀ x, memL x b → O.le K.zero x) (L : Nat) :
    nprod K O F (K.one :: a) (K.one :: b) (L + 1)
      = K.one :: lmap (fun n => K.mul (cgc K (K.one :: a) (K.one :: b) n) (F.inv (cgc K (K.one :: a) (K.one :: b) 0))) 1 L := by
  have c0 := c0_ge_one K O h1 a b ha hb
  have c0n := MigdalStrong.ne_of_one_le K O h1 h10 _ c0
  show K.mul (cgc K _ _ 0) (F.inv (cgc K _ _ 0)) :: _ = _
  rw [F.mul_inv _ c0n]

/-- **One 4D Migdal step maps Cone(r) into Cone(r₂⁴).** Bond moving by 4 = two normalised squarings (rates r → r₁ → r₂,
  r₁⁴ ≥ 4r³, r₂⁴ ≥ 4r₁³), then decimation (rate r₂ → r₂⁴). -/
theorem mk_cone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r r1 r2 : R)
    (hr0 : O.le K.zero r) (hr : O.le (K.mul (four K) r) K.one)
    (hr10 : O.le K.zero r1) (hr1 : O.le (K.mul (four K) r1) K.one) (hr20 : O.le K.zero r2)
    (hs1 : O.le (K.mul (four K) (pwR K r 3)) (pwR K r1 4)) (hs2 : O.le (K.mul (four K) (pwR K r1 3)) (pwR K r2 4))
    (a : List R) (ha : Bd K O r 0 (K.one :: a)) (L2 L4 : Nat) :
    let P2 := nprod K O F (K.one :: a) (K.one :: a) (L2 + 1)
    let P4 := nprod K O F P2 P2 (L4 + 1)
    Bd K O (pwR K r2 4) 0 (decM K O F 0 P4) := by
  intro P2 P4
  have hann : ∀ x, memL x a → O.le K.zero x := fun x hx => Bd_nn K O r 0 _ ha x (Or.inr hx)
  have b2 := norm_prod_cone K O F h1 h10 r r1 hr0 hr hr10 hs1 a a ha ha (L2 + 1)
  let t2 := lmap (fun n => K.mul (cgc K (K.one :: a) (K.one :: a) n) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) 1 L2
  have eP2 : nprod K O F (K.one :: a) (K.one :: a) (L2 + 1) = K.one :: t2 := nprod_head K O F h1 h10 a a hann hann L2
  rw [eP2] at b2
  have b4 := norm_prod_cone K O F h1 h10 r1 r2 hr10 hr1 hr20 hs2 t2 t2 b2 b2 (L4 + 1)
  have eP4 : P4 = nprod K O F (K.one :: t2) (K.one :: t2) (L4 + 1) := by
    show nprod K O F (nprod K O F (K.one :: a) (K.one :: a) (L2 + 1)) (nprod K O F (K.one :: a) (K.one :: a) (L2 + 1)) _ = _
    rw [eP2]
  rw [eP4]
  exact dec_cone K O F h1 h10 r2 hr20 0 _ b4

/-- cones are nested: Cone(s) ⊆ Cone(r) for 0 ≤ s ≤ r -/
theorem bd_mono (h1 : O.le K.zero K.one) (s r : R) (hs0 : O.le K.zero s) (hsr : O.le s r) :
    ∀ (m : Nat) (a : List R), Bd K O s m a → Bd K O r m a
  | _, [], _ => trivial
  | m, c :: a, h => by
    refine ⟨⟨h.1.1, O.le_trans _ _ _ h.1.2 ?_⟩, bd_mono h1 s r hs0 hsr (m + 1) a h.2⟩
    have := O.mul_le_mul_right _ _ _ (SU2Strong4D.pw_mono K O h1 s r hs0 hsr (4 * m)) (SU2CharExp.cN_nn K O h1 (m + 1))
    rw [K.mul_comm _ (cN K _), K.mul_comm _ (cN K _)] at this; exact this

/-- decimation keeps the leading 1 -/
theorem decM_head (h10 : K.one ≠ K.zero) (a : List R) :
    decM K O F 0 (K.one :: a) = K.one :: decM K O F 1 a := by
  show K.mul (pwR K K.one 4) (pwR K (F.inv (cN K 1)) 3) :: _ = _
  rw [SU2Strong4D.pw_one, SU2CharExp.cN_one, ← SU2CharExp.inv_uniq K O F K.one K.one h10 (K.one_mul K.one),
    SU2Strong4D.pw_one, K.one_mul]

/-- one 4D Migdal step at fixed truncation lengths -/
def mk (L : Nat) (a : List R) : List R :=
  decM K O F 0 (nprod K O F (nprod K O F (K.one :: a) (K.one :: a) (L + 1)) (nprod K O F (K.one :: a) (K.one :: a) (L + 1)) (L + 1))

/-- **The strong-coupling cone is invariant:** with h = ½, one 4D Migdal step maps Cone(h⁸) into Cone(h¹²) ⊆ Cone(h⁸). -/
theorem mk_invariant (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 8) 0 (K.one :: a)) (L : Nat) :
    Bd K O (pwR K h 12) 0 (mk K O F L a) ∧ Bd K O (pwR K h 8) 0 (mk K O F L a) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : K.mul (SU2Strong4D.two K) h = K.one := by
    show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have fh : K.mul (four K) (K.mul h h) = K.one := by
    show K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h) = K.one
    have : K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h)
        = K.mul (K.mul (SU2Strong4D.two K) h) (K.mul (SU2Strong4D.two K) h) := by lib_ring
    rw [this, th, K.one_mul]
  have pn : ∀ n, O.le K.zero (pwR K h n) := fun n => AreaLower.pw_nn K O h h0 h1 n
  have pa : ∀ m n, m ≤ n → O.le (pwR K h n) (pwR K h m) := fun m n hmn => pw_anti K O h1 h h0 hle n m hmn
  -- 4 h^k ≤ h^{k−2}
  have four_h : ∀ k, K.mul (four K) (pwR K h (k + 2)) = pwR K h k := by
    intro k
    show K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = pwR K h k
    have : K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = K.mul (pwR K h k) (K.mul (four K) (K.mul h h)) := by lib_ring
    rw [this, fh, K.mul_comm, K.one_mul]
  have fr : O.le (K.mul (four K) (pwR K h 8)) K.one := by
    rw [four_h 6]; have := pa 0 6 (Nat.zero_le _); exact this
  have fr1 : O.le (K.mul (four K) (pwR K h 5)) K.one := by
    rw [four_h 3]; exact pa 0 3 (Nat.zero_le _)
  have s1 : O.le (K.mul (four K) (pwR K (pwR K h 8) 3)) (pwR K (pwR K h 5) 4) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show 8 * 3 = 22 + 2 from rfl, four_h 22]; exact pa (5 * 4) 22 (by decide)
  have s2 : O.le (K.mul (four K) (pwR K (pwR K h 5) 3)) (pwR K (pwR K h 3) 4) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show 5 * 3 = 13 + 2 from rfl, four_h 13]; exact pa (3 * 4) 13 (by decide)
  have b := mk_cone K O F h1 h10 (pwR K h 8) (pwR K h 5) (pwR K h 3) (pn 8) fr (pn 5) fr1 (pn 3) s1 s2 a ha L L
  have e : pwR K (pwR K h 3) 4 = pwR K h 12 := by rw [Migdal.pw_pw]
  rw [e] at b
  exact ⟨b, bd_mono K O h1 _ _ (pn 12) (pa 8 12 (by decide)) 0 _ b⟩

theorem mk_head (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r : R) (a : List R) (ha : Bd K O r 0 (K.one :: a))
    (L : Nat) : mk K O F L a = K.one :: (mk K O F L a).tail := by
  have hann : ∀ x, memL x a → O.le K.zero x := fun x hx => Bd_nn K O r 0 _ ha x (Or.inr hx)
  let t2 := lmap (fun n => K.mul (cgc K (K.one :: a) (K.one :: a) n) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) 1 L
  have eP2 : nprod K O F (K.one :: a) (K.one :: a) (L + 1) = K.one :: t2 := nprod_head K O F h1 h10 a a hann hann L
  -- entries of t2 are ≥ 0
  have t2nn : ∀ x, memL x t2 → O.le K.zero x := by
    have b := norm_prod_cone K O F h1 h10 r r
    intro x hx
    have c0 := c0_ge_one K O h1 a a hann hann
    have c0n := MigdalStrong.ne_of_one_le K O h1 h10 _ c0
    have ip := F.inv_pos _ (O.le_trans _ _ _ h1 c0) c0n
    have gen : ∀ m L' x, memL x (lmap (fun n => K.mul (cgc K (K.one :: a) (K.one :: a) n) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) m L') → O.le K.zero x := by
      intro m L'
      induction L' generalizing m with
      | zero => intro x hx; exact hx.elim
      | succ L' ih =>
        intro x hx
        cases hx with
        | inl e =>
          rw [e]
          exact O.mul_nonneg _ _ (dot_nn K O _ (fun j => dot_nn K O _ (fun k => SU2CharExp.cN_nn K O h1 _) 0 _
            (fun y hy => by cases hy with | inl e' => rw [e']; exact h1 | inr h' => exact hann y h')) 0 _
            (fun y hy => by cases hy with | inl e' => rw [e']; exact h1 | inr h' => exact hann y h')) ip
        | inr h' => exact ih (m + 1) x h'
    exact gen 1 L x hx
  have eP4 := nprod_head K O F h1 h10 t2 t2 t2nn t2nn L
  have E : ∃ t, mk K O F L a = K.one :: t := ⟨_, by
    show decM K O F 0 (nprod K O F (nprod K O F (K.one :: a) (K.one :: a) (L + 1)) (nprod K O F (K.one :: a) (K.one :: a) (L + 1)) (L + 1)) = _
    rw [eP2, eP4, decM_head K O F h10]⟩
  obtain ⟨t, E⟩ := E
  rw [E]; rfl

theorem mk_head_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : List R)
    (hann : ∀ x, memL x a → O.le K.zero x) (L : Nat) : mk K O F L a = K.one :: (mk K O F L a).tail := by
  let t2 := lmap (fun n => K.mul (cgc K (K.one :: a) (K.one :: a) n) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) 1 L
  have eP2 : nprod K O F (K.one :: a) (K.one :: a) (L + 1) = K.one :: t2 := nprod_head K O F h1 h10 a a hann hann L
  -- entries of t2 are ≥ 0
  have t2nn : ∀ x, memL x t2 → O.le K.zero x := by
    intro x hx
    have c0 := c0_ge_one K O h1 a a hann hann
    have c0n := MigdalStrong.ne_of_one_le K O h1 h10 _ c0
    have ip := F.inv_pos _ (O.le_trans _ _ _ h1 c0) c0n
    have gen : ∀ m L' x, memL x (lmap (fun n => K.mul (cgc K (K.one :: a) (K.one :: a) n) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) m L') → O.le K.zero x := by
      intro m L'
      induction L' generalizing m with
      | zero => intro x hx; exact hx.elim
      | succ L' ih =>
        intro x hx
        cases hx with
        | inl e =>
          rw [e]
          exact O.mul_nonneg _ _ (dot_nn K O _ (fun j => dot_nn K O _ (fun k => SU2CharExp.cN_nn K O h1 _) 0 _
            (fun y hy => by cases hy with | inl e' => rw [e']; exact h1 | inr h' => exact hann y h')) 0 _
            (fun y hy => by cases hy with | inl e' => rw [e']; exact h1 | inr h' => exact hann y h')) ip
        | inr h' => exact ih (m + 1) x h'
    exact gen 1 L x hx
  have eP4 := nprod_head K O F h1 h10 t2 t2 t2nn t2nn L
  have E : ∃ t, mk K O F L a = K.one :: t := ⟨_, by
    show decM K O F 0 (nprod K O F (nprod K O F (K.one :: a) (K.one :: a) (L + 1)) (nprod K O F (K.one :: a) (K.one :: a) (L + 1)) (L + 1)) = _
    rw [eP2, eP4, decM_head K O F h10]⟩
  obtain ⟨t, E⟩ := E
  rw [E]; rfl

/-- iterated Migdal steps, kept in the form 1 :: tail -/
def mkIt (L : Nat) (a : List R) : Nat → List R
  | 0 => a
  | k + 1 => (mk K O F L (mkIt L a k)).tail

/-- **The strong-coupling cone Cone(2⁻⁸) is invariant under every number of 4D Migdal steps.** -/
theorem mk_forever (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 8) 0 (K.one :: a)) (L : Nat) :
    ∀ k, Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F L a k)
  | 0 => ha
  | k + 1 => by
    have ih := mk_forever h1 h10 h hh h0 a ha L k
    have inv := (mk_invariant K O F h1 h10 h hh h0 _ ih L).2
    rw [mk_head K O F h1 h10 (pwR K h 8) _ ih L] at inv
    exact inv

/-- **A larger invariant cone:** with h = ½, one 4D Migdal step maps Cone(h⁴) = Cone(1/16) into itself
  (r = h⁴, r₁ = h², r₂ = h; both rate conditions hold, the second with equality). -/
theorem mk_invariant16 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 4) 0 (K.one :: a)) (L : Nat) :
    Bd K O (pwR K h 4) 0 (mk K O F L a) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : K.mul (SU2Strong4D.two K) h = K.one := by
    show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have fh : K.mul (four K) (K.mul h h) = K.one := by
    show K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h) = K.one
    have : K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h)
        = K.mul (K.mul (SU2Strong4D.two K) h) (K.mul (SU2Strong4D.two K) h) := by lib_ring
    rw [this, th, K.one_mul]
  have pn : ∀ n, O.le K.zero (pwR K h n) := fun n => AreaLower.pw_nn K O h h0 h1 n
  have pa : ∀ m n, m ≤ n → O.le (pwR K h n) (pwR K h m) := fun m n hmn => pw_anti K O h1 h h0 hle n m hmn
  have four_h : ∀ k, K.mul (four K) (pwR K h (k + 2)) = pwR K h k := by
    intro k
    show K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = pwR K h k
    have : K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = K.mul (pwR K h k) (K.mul (four K) (K.mul h h)) := by lib_ring
    rw [this, fh, K.mul_comm, K.one_mul]
  have fr : O.le (K.mul (four K) (pwR K h 4)) K.one := by rw [four_h 2]; exact pa 0 2 (Nat.zero_le _)
  have fr1 : O.le (K.mul (four K) (pwR K h 2)) K.one := by rw [four_h 0]; exact O.le_refl _
  have s1 : O.le (K.mul (four K) (pwR K (pwR K h 4) 3)) (pwR K (pwR K h 2) 4) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show 4 * 3 = 10 + 2 from rfl, four_h 10]; exact pa (2 * 4) 10 (by decide)
  have s2 : O.le (K.mul (four K) (pwR K (pwR K h 2) 3)) (pwR K (pwR K h 1) 4) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show 2 * 3 = 4 + 2 from rfl, four_h 4]; exact O.le_refl _
  have b := mk_cone K O F h1 h10 (pwR K h 4) (pwR K h 2) (pwR K h 1) (pn 4) fr (pn 2) fr1 (pn 1) s1 s2 a ha L L
  rw [Migdal.pw_pw] at b
  exact b

/-- every iterate stays in Cone(1/16) -/
theorem mk_forever16 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 4) 0 (K.one :: a)) (L : Nat) :
    ∀ k, Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F L a k)
  | 0 => ha
  | k + 1 => by
    have ih := mk_forever16 h1 h10 h hh h0 a ha L k
    have inv := mk_invariant16 K O F h1 h10 h hh h0 _ ih L
    rw [mk_head K O F h1 h10 (pwR K h 4) _ ih L] at inv
    exact inv

end MigdalCone

#print axioms MigdalCone.bd_of_fun
#print axioms MigdalCone.c0_ge_one
#print axioms MigdalCone.norm_prod_cone
#print axioms MigdalCone.dec_cone
#print axioms MigdalCone.mk_cone
#print axioms MigdalCone.mk_invariant
#print axioms MigdalCone.mk_forever
#print axioms MigdalCone.mk_forever16
