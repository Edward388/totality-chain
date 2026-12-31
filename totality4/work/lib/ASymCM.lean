/-
  lib/ASymCM.lean — T46 shared library (G2515–G2516, for agent1 (Sym^k functoriality of CM forms, trace level)):
  for a CM form the k-th symmetric power splits into powers of the Hecke character (π ↦ π^j):
    hecke_V      LibHeckeS.hecke = LibAVPoly.V
    sym_split    V_{n+2} = W_{n+2} + p V_n        (W = Lucas traces π^j + π̄^j;  Sym^{n+2} = ψ^{n+2} ⊕ Sym^n ⊗ |·|)
    sym3_split   V_3 = W_3 + p W_1               (Sym³ = ψ³ ⊕ ψ|·|)
    aZ_sym_cm    split p, normalized π:  aZ(p^{m+2}) = tr(π^{m+2}) + p aZ(p^m),  with π^{m+2} normalized
    aZ_sym3_cm   aZ(p)³ − 2p aZ(p) = tr(π³) + p aZ(p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AHeckeRel
import lib.HeckeS

namespace LibASymCM
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat LibARec
  LibAVPoly LibHeckeS LibNormSplit

theorem hecke_V_pair (t p : Int) : ∀ n, hecke t p n = V t p n ∧ hecke t p (n + 1) = V t p (n + 1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := hecke_V_pair t p n
    refine ⟨h1, ?_⟩
    show t * hecke t p (n + 1) - p * hecke t p n = t * V t p (n + 1) - p * V t p n
    rw [h0, h1]

theorem hecke_V (t p : Int) (n : Nat) : hecke t p n = V t p n := (hecke_V_pair t p n).1

/-- **Sym^{n+2} = ψ^{n+2} ⊕ Sym^n ⊗ |·|** (trace level). -/
theorem sym_split (t p : Int) (n : Nat) : V t p (n + 2) = lucas t p (n + 2) + p * V t p n := by
  rw [luc_hecke, hecke_V, hecke_V]
  generalize V t p (n + 2) = A
  generalize V t p n = B
  lib_int

theorem sym3_split (t p : Int) : V t p 3 = lucas t p 3 + p * lucas t p 1 := by
  show t * (t * t - p * 1) - p * t = t * (t * t - p * 2) - p * t + p * t
  lib_int

/-- **The coefficient at p^{m+2} splits as tr ψ^{m+2} + p a(p^m).** -/
theorem aZ_sym_cm (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    aZ k e (pN p (m + 2)) = (add (pw ((k + 2 : Nat) : Int) (x, y) (m + 2)) (pw ((k + 2 : Nat) : Int) (cj (x, y)) (m + 2))).1
      + (p : Int) * aZ k e (pN p m) ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (x, y) (m + 2)) := by
  have hv := aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  refine ⟨?_, nrm_pw h1 (prime_of_table h1 hp) _ hK _ hπ (m + 2)⟩
  rw [T_int, hv (m + 2), hv m, ea, ← hxy]
  exact sym_split _ _ m

/-- **Sym³ of a CM form at a split prime: tr ψ³ + p tr ψ.** -/
theorem aZ_sym3_cm (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    aZ k e p * aZ k e p * aZ k e p - 2 * (p : Int) * aZ k e p =
      (add (pw ((k + 2 : Nat) : Int) (x, y) 3) (pw ((k + 2 : Nat) : Int) (cj (x, y)) 3)).1 + (p : Int) * aZ k e p := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  rw [T_int, ea, ← hxy]
  show (2 * x + y) * (2 * x + y) * (2 * x + y) - 2 * N _ x y * (2 * x + y) =
    (2 * x + y) * ((2 * x + y) * (2 * x + y) - N _ x y * 2) - N _ x y * (2 * x + y) + N _ x y * (2 * x + y)
  generalize 2 * x + y = T
  generalize N ((k + 2 : Nat) : Int) x y = P
  lib_int

end LibASymCM

#print axioms LibASymCM.hecke_V
#print axioms LibASymCM.sym_split
#print axioms LibASymCM.sym3_split
#print axioms LibASymCM.aZ_sym_cm
#print axioms LibASymCM.aZ_sym3_cm

#print axioms LibASymCM.hecke_V_pair
