/-
  lib/ARat.lean — T46 shared library (G2467–G2469, for agent1 T48 (the CM newform has integer coefficients)):
    mapC, mem_mapC, nd_mapC, sum_mapC    conjugating a list (own tools)
    cj_perm       conjugation permutes the normalized elements of norm n
    a_rat         a(n) = (aZ(n), 0)
    aZ            the integer coefficient a(n).1
    aZ_mult       Cop m n ⇒ aZ(mn) = aZ(m) aZ(n)
    aZ_rec        aZ(p^{m+2}) = aZ(p) aZ(p^{m+1}) − p aZ(p^m)
    ramanujan     split p = N(x, y): aZ(p)² + d y² = 4p
    aZ_inert      aZ(q) = 0 for inert q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AMult
import lib.BoxBound

namespace LibARat
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibFactorStrict LibInertA LibPiDvd LibApq LibAPn LibARec LibAPow LibAMult
  LibPrimeRepUnique LibBoxBound

def mapC : List (Int × Int) → List (Int × Int)
  | [] => []
  | g :: L => cj g :: mapC L

theorem mem_mapC : ∀ (L : List (Int × Int)) (g : Int × Int), g ∈ mapC L ↔ ∃ h, h ∈ L ∧ g = cj h
  | [], g => ⟨(fun h => nomatch h), (fun hex => by obtain ⟨_, h, _⟩ := hex; exact nomatch h)⟩
  | a :: L, g => ⟨fun h => by
      cases mem_cons_split h with
      | inl e => exact ⟨a, List.Mem.head L, e⟩
      | inr h' =>
        obtain ⟨b, hb, e⟩ := (mem_mapC L g).1 h'
        exact ⟨b, List.Mem.tail a hb, e⟩,
    fun ⟨b, hb, e⟩ => by
      cases mem_cons_split hb with
      | inl e' => rw [e, e']; exact List.Mem.head _
      | inr h' => exact List.Mem.tail _ ((mem_mapC L g).2 ⟨b, h', e⟩)⟩

theorem nd_mapC : ∀ L : List (Int × Int), ND L → ND (mapC L)
  | [], _ => ND.nil
  | a :: L, ND.cons ha hL => ND.cons (fun h => by
      obtain ⟨b, hb, e⟩ := (mem_mapC L _).1 h
      have : a = b := by rw [← cj_cj a, e, cj_cj]
      rw [this] at ha; exact ha hb) (nd_mapC L hL)

theorem cj_add : ∀ a b : Int × Int, cj (add a b) = add (cj a) (cj b)
  | (a1, a2), (b1, b2) => by
    show ((a1 + b1 + (a2 + b2), -(a2 + b2)) : Int × Int) = (a1 + a2 + (b1 + b2), -a2 + -b2)
    exact pair_eq (by lib_int) (by lib_int)

theorem sum_mapC : ∀ L : List (Int × Int), sumL (mapC L) = cj (sumL L)
  | [] => by show ((0, 0) : Int × Int) = (0 + 0, -0); exact pair_eq (by lib_int) (by lib_int)
  | a :: L => by
    show add (cj a) (sumL (mapC L)) = cj (add a (sumL L))
    rw [sum_mapC L, cj_add]

/-- **Conjugation permutes the normalized elements of norm n.** -/
theorem cj_perm (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (n : Nat) :
    ∀ g, g ∈ nrmL k e n ↔ g ∈ mapC (nrmL k e n) := fun g => by
  have back : ∀ h, h ∈ nrmL k e n → cj h ∈ nrmL k e n := fun h hh => by
    obtain ⟨h1, h2⟩ := (nrmL_iff k e n h).1 hh
    exact (nrmL_iff k e n _).2 ⟨(nm_cj _ h).trans h1, nrm_cj _ hK h h2⟩
  refine ⟨fun hg => (mem_mapC _ g).2 ⟨cj g, back g hg, (cj_cj g).symm⟩, fun hg => ?_⟩
  obtain ⟨h, hh, e1⟩ := (mem_mapC _ g).1 hg
  rw [e1]; exact back h hh

def aZ (k e n : Nat) : Int := (aS k e n).1

/-- **a(n) is rational.** -/
theorem a_rat (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (n : Nat) :
    aS k e n = (aZ k e n, 0) := by
  have hs := sum_eq _ (nd_nrmL k e n) _ (nd_mapC _ (nd_nrmL k e n)) (cj_perm k e hK n)
  rw [sum_mapC] at hs
  show sumL (nrmL k e n) = ((sumL (nrmL k e n)).1, 0)
  generalize sumL (nrmL k e n) = s at hs ⊢
  obtain ⟨s1, s2⟩ := s
  have e2 : s2 = -s2 := congrArg Prod.snd hs
  have h0 : (2 : Int) * s2 = 0 := by
    calc (2 : Int) * s2 = s2 + s2 := by lib_int
      _ = s2 + -s2 := by rw [← e2]
      _ = 0 := by lib_int
  cases int_mul_zero h0 with
  | inl h => exact absurd h (by decide)
  | inr h => rw [h]

/-- **aZ is multiplicative.** -/
theorem aZ_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e)
    (m n : Nat) (hm : 0 < m) (hc : Cop m n) : aZ k e (m * n) = aZ k e m * aZ k e n := by
  have h := hM m n hm hc
  rw [a_rat k e hK (m * n), a_rat k e hK m, a_rat k e hK n] at h
  have h1 := congrArg Prod.fst h
  refine h1.trans ?_
  show mulA _ (aZ k e m) 0 (aZ k e n) 0 = _
  unfold mulA; lib_int

/-- **Integer Hecke recursion.** -/
theorem aZ_rec (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    aZ k e (pN p (m + 2)) = aZ k e p * aZ k e (pN p (m + 1)) - (p : Int) * aZ k e (pN p m) := by
  have h := a_rec k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m
  rw [a_rat k e hK (pN p (m + 2)), a_rat k e hK p, a_rat k e hK (pN p (m + 1)), a_rat k e hK (pN p m)] at h
  have h1' := congrArg Prod.fst h
  refine h1'.trans ?_
  show mulA _ (aZ k e p) 0 (aZ k e (pN p (m + 1))) 0 + mulA _ (-(p : Int)) 0 (aZ k e (pN p m)) 0 = _
  unfold mulA; lib_int

/-- **Ramanujan identity at a split prime.** -/
theorem ramanujan (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    aZ k e p * aZ k e p + ((e + 1 : Nat) : Int) * (y * y) = 4 * (p : Int) := by
  have h := a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst h
  rw [ea, ← hK, ← hxy, four_norm]

/-- **aZ(q) = 0 for inert q.** -/
theorem aZ_inert (k e : Nat) (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) : aZ k e q = 0 := by
  show (aS k e q).1 = 0
  rw [a_inert k e q h1 hI]

end LibARat

#print axioms LibARat.nd_mapC
#print axioms LibARat.sum_mapC
#print axioms LibARat.cj_perm
#print axioms LibARat.a_rat
#print axioms LibARat.aZ_mult
#print axioms LibARat.aZ_rec
#print axioms LibARat.ramanujan
#print axioms LibARat.aZ_inert

#print axioms LibARat.mem_mapC
#print axioms LibARat.cj_add
