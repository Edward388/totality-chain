/-
  T330 piece 2169. found/Pnp2169 -- the instruction lists of the last-toucher branch body (route (a)-2,
  concrete checker H10 step (v), part (E6) F6d). LckL is the last-toucher test (LckAt, Pnp2126) with its
  own string index k (the generated LckAtL of Pnp2168 reads the string index from the start label, a
  naming artifact of the generator; lck_of_code here keeps them apart). IncsL lists c increments
  (IncsAt, Pnp2127), LoadL the load of one branch (LoadAt: claimed-field read, copy, increment, high
  register read, increments), and BrL one branch (BrAt, Pnp2129: two decimal reads, the load, the flag
  pop and the last-toucher test). Each X_of_code gives the layout from a program holding the list.

  LckL, LckL_len, lck_of_code, iE, IncsL, incsL_len, incs_of_code, LoadL, LoadL_len, load_of_code, BrL,
  br_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2168
import found.Pnp2167

namespace Found.Pnp2169

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1929 (code_app code_cons code_eq)
open Found.Pnp1922 (IIncAtL IIncAt_of_code)
open Found.Pnp2168 (LtCpAtL LtCpAtL_len PAtL PAtL_len g_LtCpAt g_PAt CofAtL CofAtL_len CofAt_of_code HiRAtL HiRAtL_len HiRAt_of_code)
open Found.Pnp2164 (DecBAtL DecBAtL_len DecBAt_of_code)

def LckL (o k Ss Sw G Jk T U Wr Nr H Acc Rej : Nat) (ps : List Bool) : List IIns :=
  LtCpAtL o Wr Nr (G + 1) (G + 4) (G + 2) (o + 36) Acc ++ (PAtL (o + 36) k Ss Sw G Wr Jk T H Rej Acc ps ++ (LtCpAtL (o + ps.length + 138) U Nr (G + 1) (G + 4) (G + 2) (o + ps.length + 174) Rej ++ (PAtL (o + ps.length + 174) k Ss Sw G U Jk T H (o + 2 * ps.length + 276) Rej ps ++ (LtCpAtL (o + 2 * ps.length + 276) U Wr (G + 1) (G + 4) (G + 2) (o + 2 * ps.length + 312) Acc ++ (LtCpAtL (o + 2 * ps.length + 312) Wr Nr (G + 1) (G + 4) (G + 2) (o + 2 * ps.length + 348) Acc ++ (PAtL (o + 2 * ps.length + 348) k Ss Sw G Wr Jk T H Rej Acc ps ++ []))))))

theorem LckL_len (o k Ss Sw G Jk T U Wr Nr H Acc Rej : Nat) (ps : List Bool) : (LckL o k Ss Sw G Jk T U Wr Nr H Acc Rej ps).length = 3 * ps.length + 450 := by
  unfold LckL
  rewrite [Found.Pnp668.len_app, LtCpAtL_len, Found.Pnp668.len_app, PAtL_len, Found.Pnp668.len_app, LtCpAtL_len, Found.Pnp668.len_app, PAtL_len, Found.Pnp668.len_app, LtCpAtL_len, Found.Pnp668.len_app, LtCpAtL_len, Found.Pnp668.len_app, PAtL_len, Found.Pnp2168.len_nil]
  lib_nat

theorem lck_of_code (q : List IIns) (o k Ss Sw G Jk T U Wr Nr H Acc Rej : Nat) (ps : List Bool) (h : CodeAt q o (LckL o k Ss Sw G Jk T U Wr Nr H Acc Rej ps)) :
    Found.Pnp2126.LckAt q k Ss Sw G Jk T U Wr Nr H o (o + 36) (o + ps.length + 138) (o + ps.length + 174) (o + 2 * ps.length + 276) (o + 2 * ps.length + 312) (o + 2 * ps.length + 348) Acc Rej ps := by
  have s0 := code_app q (o) _ _ h
  have r1 := code_eq q _ (o + 36) _ (by rewrite [LtCpAtL_len]; lib_nat) s0.2
  have s1 := code_app q (o + 36) _ _ r1
  have r2 := code_eq q _ (o + ps.length + 138) _ (by rewrite [PAtL_len]; lib_nat) s1.2
  have s2 := code_app q (o + ps.length + 138) _ _ r2
  have r3 := code_eq q _ (o + ps.length + 174) _ (by rewrite [LtCpAtL_len]; lib_nat) s2.2
  have s3 := code_app q (o + ps.length + 174) _ _ r3
  have r4 := code_eq q _ (o + 2 * ps.length + 276) _ (by rewrite [PAtL_len]; lib_nat) s3.2
  have s4 := code_app q (o + 2 * ps.length + 276) _ _ r4
  have r5 := code_eq q _ (o + 2 * ps.length + 312) _ (by rewrite [LtCpAtL_len]; lib_nat) s4.2
  have s5 := code_app q (o + 2 * ps.length + 312) _ _ r5
  have r6 := code_eq q _ (o + 2 * ps.length + 348) _ (by rewrite [LtCpAtL_len]; lib_nat) s5.2
  have s6 := code_app q (o + 2 * ps.length + 348) _ _ r6
  exact ⟨g_LtCpAt q (o) o Wr Nr (G + 1) (G + 4) (G + 2) (o + 36) Acc s0.1 rfl,
    g_PAt q (o + 36) (o + 36) k Ss Sw G Wr Jk T H Rej Acc ps s1.1 rfl,
    g_LtCpAt q (o + ps.length + 138) (o + ps.length + 138) U Nr (G + 1) (G + 4) (G + 2) (o + ps.length + 174) Rej s2.1 rfl,
    g_PAt q (o + ps.length + 174) (o + ps.length + 174) k Ss Sw G U Jk T H (o + 2 * ps.length + 276) Rej ps s3.1 rfl,
    g_LtCpAt q (o + 2 * ps.length + 276) (o + 2 * ps.length + 276) U Wr (G + 1) (G + 4) (G + 2) (o + 2 * ps.length + 312) Acc s4.1 rfl,
    g_LtCpAt q (o + 2 * ps.length + 312) (o + 2 * ps.length + 312) Wr Nr (G + 1) (G + 4) (G + 2) (o + 2 * ps.length + 348) Acc s5.1 rfl,
    g_PAt q (o + 2 * ps.length + 348) (o + 2 * ps.length + 348) k Ss Sw G Wr Jk T H Rej Acc ps s6.1 rfl⟩

def iE : Nat -> Nat -> Nat
  | o, 0 => o
  | o, c + 1 => iE (o + 7) c

def IncsL (H t : Nat) : Nat -> Nat -> List IIns
  | _, 0 => []
  | o, c + 1 => IIncAtL o H t ++ IncsL H t (o + 7) c

theorem incsL_len (H t : Nat) : forall o c, o + (IncsL H t o c).length = iE o c
  | _, 0 => rfl
  | o, c + 1 => by
    show o + (IIncAtL o H t ++ IncsL H t (o + 7) c).length = iE (o + 7) c
    rw [Found.Pnp668.len_app, <- Nat.add_assoc]
    exact incsL_len H t (o + 7) c

theorem incs_of_code (q : List IIns) (H t : Nat) : forall o c, CodeAt q o (IncsL H t o c) -> Found.Pnp2127.IncsAt q o H t c (iE o c)
  | _, 0, _ => rfl
  | o, c + 1, h => by
    obtain ⟨c1, c2⟩ := code_app q _ _ _ h
    exact ⟨IIncAt_of_code q o H t c1, incs_of_code q H t (o + 7) c c2⟩

def LoadL (o k Sw Ss G J P U Nr Jk H e : Nat) (ps1 ps2 : List Bool) : List IIns :=
  CofAtL o k Sw G J P U (o + ps1.length + 85) ps1 ++ (Found.Pnp1921.copyL (o + ps1.length + 85) J Nr (G + 2) (o + ps1.length + 85 + 12) ++
    (IIncAtL (o + ps1.length + 85 + 12) Nr (G + 2) ++ (HiRAtL (o + ps1.length + 85 + 19) k Ss Sw G Nr Jk H (o + ps1.length + 85 + 19 + (ps2.length + 64)) ps2 ++
    IncsL H (G + 2) (o + ps1.length + 85 + 19 + (ps2.length + 64)) e)))

theorem load_of_code (q : List IIns) (o k Sw Ss G J P U Nr Jk H e : Nat) (ps1 ps2 : List Bool) (h : CodeAt q o (LoadL o k Sw Ss G J P U Nr Jk H e ps1 ps2)) :
    Found.Pnp2127.LoadAt q o k Sw Ss G J P U Nr Jk H e (o + ps1.length + 85) (o + ps1.length + 85 + 19 + (ps2.length + 64))
      (iE (o + ps1.length + 85 + 19 + (ps2.length + 64)) e) ps1 ps2 := by
  obtain ⟨c1, r1⟩ := code_app q _ _ _ h
  rw [CofAtL_len, <- Nat.add_assoc] at r1
  obtain ⟨c2, r2⟩ := code_app q _ _ _ r1
  obtain ⟨c3, r3⟩ := code_app q _ _ _ r2
  obtain ⟨c4, c5⟩ := code_app q _ _ _ r3
  rw [HiRAtL_len] at c5
  exact ⟨CofAt_of_code q o k Sw G J P U _ ps1 c1, Found.Pnp1921.copy_of_code q _ J Nr (G + 2) _ c2,
    IIncAt_of_code q _ Nr (G + 2) (code_eq q _ _ _ rfl c3), HiRAt_of_code q _ k Ss Sw G Nr Jk H _ ps2 (code_eq q _ _ _ rfl c4),
    incs_of_code q H (G + 2) _ e (code_eq q _ _ _ rfl c5)⟩

def bO3 (o e : Nat) (ps1 ps2 : List Bool) : Nat := iE (o + 56 + ps1.length + 85 + 19 + (ps2.length + 64)) e

def BrL (o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e Acc Rej : Nat) (psK Wps : Nat -> List Bool) : List IIns :=
  DecBAtL o k2 pp J (G + 2) (o + 28) ++ (DecBAtL (o + 28) k2 pp Wr (G + 2) (o + 56) ++
    (LoadL (o + 56) k Sw Ss G J P U Nr Jk H e (Wps (2 * r + e)) (psK r) ++
    (.base (.pop U (bO3 o e (Wps (2 * r + e)) (psK r) + 1) (bO3 o e (Wps (2 * r + e)) (psK r) + 1)
        (bO3 o e (Wps (2 * r + e)) (psK r) + 1 + (psK r).length + 138)) ::
      LckL (bO3 o e (Wps (2 * r + e)) (psK r) + 1) k Ss Sw G Jk T U Wr Nr H Acc Rej (psK r))))

theorem LoadL_len (o k Sw Ss G J P U Nr Jk H e : Nat) (ps1 ps2 : List Bool) :
    o + (LoadL o k Sw Ss G J P U Nr Jk H e ps1 ps2).length = iE (o + ps1.length + 85 + 19 + (ps2.length + 64)) e := by
  unfold LoadL
  rw [Found.Pnp668.len_app, Found.Pnp668.len_app, Found.Pnp668.len_app, Found.Pnp668.len_app, CofAtL_len, HiRAtL_len,
    <- incsL_len H (G + 2) (o + ps1.length + 85 + 19 + (ps2.length + 64)) e]
  show o + (ps1.length + 85 + (12 + (7 + (ps2.length + 64 + (IncsL H (G + 2) (o + ps1.length + 85 + 19 + (ps2.length + 64)) e).length)))) =
    o + ps1.length + 85 + 19 + (ps2.length + 64) + (IncsL H (G + 2) (o + ps1.length + 85 + 19 + (ps2.length + 64)) e).length
  generalize (IncsL H (G + 2) (o + ps1.length + 85 + 19 + (ps2.length + 64)) e).length = X
  lib_nat

theorem br_of_code (q : List IIns) (o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e Acc Rej : Nat) (psK Wps : Nat -> List Bool)
    (h : CodeAt q o (BrL o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e Acc Rej psK Wps)) :
    Found.Pnp2129.BrAt q o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e (o + 28) (o + 56)
      (o + 56 + (Wps (2 * r + e)).length + 85) (o + 56 + (Wps (2 * r + e)).length + 85 + 19 + ((psK r).length + 64))
      (bO3 o e (Wps (2 * r + e)) (psK r))
      (bO3 o e (Wps (2 * r + e)) (psK r) + 1) (bO3 o e (Wps (2 * r + e)) (psK r) + 1 + 36)
      (bO3 o e (Wps (2 * r + e)) (psK r) + 1 + (psK r).length + 138) (bO3 o e (Wps (2 * r + e)) (psK r) + 1 + (psK r).length + 174)
      (bO3 o e (Wps (2 * r + e)) (psK r) + 1 + 2 * (psK r).length + 276) (bO3 o e (Wps (2 * r + e)) (psK r) + 1 + 2 * (psK r).length + 312)
      (bO3 o e (Wps (2 * r + e)) (psK r) + 1 + 2 * (psK r).length + 348) Acc Rej psK Wps := by
  obtain ⟨c1, r1⟩ := code_app q _ _ _ h
  rw [DecBAtL_len] at r1
  obtain ⟨c2, r2⟩ := code_app q _ _ _ r1
  rw [DecBAtL_len] at r2
  obtain ⟨c3, r3⟩ := code_app q _ _ _ (code_eq q _ (o + 56) _ (by lib_nat) r2)
  rw [LoadL_len] at r3
  obtain ⟨i4, c5⟩ := code_cons q _ _ _ r3
  exact ⟨DecBAt_of_code q o k2 pp J (G + 2) _ c1, DecBAt_of_code q _ k2 pp Wr (G + 2) _ c2,
    load_of_code q _ k Sw Ss G J P U Nr Jk H e _ _ c3, i4, lck_of_code q _ k Ss Sw G Jk T U Wr Nr H Acc Rej (psK r) c5⟩

end Found.Pnp2169

#print axioms Found.Pnp2169.LckL
#print axioms Found.Pnp2169.LckL_len
#print axioms Found.Pnp2169.lck_of_code
#print axioms Found.Pnp2169.iE
#print axioms Found.Pnp2169.IncsL
#print axioms Found.Pnp2169.incsL_len
#print axioms Found.Pnp2169.incs_of_code
#print axioms Found.Pnp2169.LoadL
#print axioms Found.Pnp2169.load_of_code
#print axioms Found.Pnp2169.bO3
#print axioms Found.Pnp2169.BrL
#print axioms Found.Pnp2169.LoadL_len
#print axioms Found.Pnp2169.br_of_code
