import Mathlib

-- Su, Appendix A.6. The odd exponent is k = 2*z + 1.
open Polynomial
noncomputable section

def balaT (p : Polynomial ℤ) :=
  (2*X+1) * ((2*X+5) * p.comp (X+4) - (2*X+4) * p.comp (X+3))

lemma balaShift (p : Polynomial ℤ) : (2 : Polynomial ℤ) ∣ p.comp (X+4) - p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,← mul_sub]
    apply dvd_mul_of_dvd_right
    have d : (2 : Polynomial ℤ) ∣ (X+4)-X := ⟨2, by ring⟩
    exact dvd_trans d (sub_dvd_pow_sub_pow _ _ n)

lemma balaEven (p : Polynomial ℤ) : (2 : Polynomial ℤ) ∣ balaT p - p := by
  obtain ⟨q,h⟩ := balaShift p
  refine ⟨q + (2*X^2+6*X+2)*p.comp (X+4) - (2*X+1)*(X+2)*p.comp (X+3),?_⟩
  unfold balaT
  linear_combination h

lemma balaLin (n : ℕ) (p q : Polynomial ℤ) (r : ℕ) :
    balaT^[n] (p + 2^r*q) = balaT^[n] p + 2^r*balaT^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    unfold balaT
    simp only [add_comp,mul_comp,pow_comp,show (2 : Polynomial ℤ) = 1 + 1 by norm_num,
      one_comp]
    ring

theorem balaLift (r : ℕ) (p : Polynomial ℤ) :
    (2 : Polynomial ℤ)^(r+1) ∣ balaT^[2^r] p - p := by
  induction r generalizing p with
  | zero => simpa using balaEven p
  | succ r ih =>
    obtain ⟨q,hq⟩ := ih p
    obtain ⟨v,hv⟩ := ih q
    have e := sub_eq_iff_eq_add'.mp hq
    have f := sub_eq_iff_eq_add'.mp hv
    refine ⟨q + 2^r*v,?_⟩
    rw [pow_succ 2 r, Nat.mul_two, Function.iterate_add_apply, e, balaLin, e, f]
    ring

def balaB : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n+1, k => k*((k+4)*balaB n (k+8) - (k+3)*balaB n (k+6))

lemma balaEval (n : ℕ) (z : ℤ) :
    (balaT^[n] 1).eval z = balaB n (2*z+1) := by
  induction n generalizing z with
  | zero => simp [balaB]
  | succ n ih =>
    rw [Function.iterate_succ_apply',balaB]
    rw [balaT]
    simp only [eval_mul,eval_add,eval_sub,eval_comp,eval_X,eval_one,eval_ofNat,ih]
    rw [show 2*(z+4)+1 = 2*z+1+8 by ring,show 2*(z+3)+1 = 2*z+1+6 by ring]
    ring

theorem balaTwo (n r : ℕ) :
    (2 : ℤ)^(r+1) ∣ balaB (n+2^r) 1 - balaB n 1 := by
  have h := balaLift r (balaT^[n] 1)
  rw [← Function.iterate_add_apply,Nat.add_comm (2^r) n] at h
  obtain ⟨q,hq⟩ := h
  have e := congrArg (Polynomial.eval (0:ℤ)) hq
  simp only [eval_sub,eval_mul,eval_pow,eval_ofNat,balaEval,mul_zero,zero_add] at e
  exact ⟨q.eval 0,e⟩

lemma balaModThree (n : ℕ) (k : ℤ) :
    (3 : ℤ) ∣ balaB (n+1) k - (-1 : ℤ)^n * k := by
  induction n generalizing k with
  | zero =>
    refine ⟨0, ?_⟩
    simp [balaB]
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (k+8)
    obtain ⟨b,hb⟩ := ih (k+6)
    rw [balaB, sub_eq_iff_eq_add'.mp ha, sub_eq_iff_eq_add'.mp hb, pow_succ]
    refine ⟨k*((k+4)*a - (k+3)*b + (-1)^n*(k+5)), ?_⟩
    ring

theorem balaPeriodThree (n : ℕ) (k : ℤ) :
    (3 : ℤ) ∣ balaB (n+1+2) k - balaB (n+1) k := by
  have h := balaModThree (n+2) k
  rw [pow_add, show (-1 : ℤ)^2 = 1 by norm_num, mul_one] at h
  rw [show n+1+2 = n+2+1 by omega]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h (balaModThree n k)

-- Work on each residue class separately, retaining coefficient divisibility.
abbrev BP := Polynomial ℤ

def bP : ℕ → BP → BP
  | 0, _ => 1
  | n+1, k => k*((k+4)*bP n (k+8) - (k+3)*bP n (k+6))

def bDelta (t n : ℕ) (k : BP) := bP (n+t) k - bP n k

lemma bRec (t n : ℕ) (k : BP) :
    bDelta t (n+1) k = k*((k+4)*bDelta t n (k+8) - (k+3)*bDelta t n (k+6)) := by
  unfold bDelta
  rw [show n+1+t = n+t+1 by omega, bP, bP]
  ring

lemma bCubic (a : ℤ) (x : BP) :
    (3 : BP) ∣ (3*x+C a)^3 - (3*x+C a) := by
  have d : (3 : ℤ) ∣ a^3-a := by
    have h : (a : ZMod 3)^3 - a = 0 := by
      generalize (a : ZMod 3) = u
      revert u
      decide
    change ((3 : ℕ) : ℤ) ∣ a^3-a
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  obtain ⟨b,hb⟩ := d
  have e := congrArg (C : ℤ →+* BP) hb
  simp only [map_sub,map_pow,map_mul,map_ofNat] at e
  refine ⟨9*x^3+9*x^2*C a+3*x*C a^2-x+C b,?_⟩
  linear_combination e

def bDiv (r t n : ℕ) := ∀ (a : ℤ) (x : BP), (3 : BP)^r ∣ bDelta t n (3*x+C a)

lemma bStep (r t n : ℕ) (h : bDiv r t n) (a : ℤ) (x : BP) :
    (3 : BP)^(r+1) ∣ bDelta t (n+2) (3*x+C a) + bDelta t (n+1) (3*x+C a+6) := by
  let k := 3*x+C a
  have dh (i : ℕ) : (3 : BP)^r ∣ bDelta t n (k+i) := by
    simpa [k,add_assoc] using h (a+i) x
  obtain ⟨u,hu⟩ := dh 16
  obtain ⟨v,hv⟩ := dh 14
  obtain ⟨w,hw⟩ := dh 12
  obtain ⟨c,hc⟩ : (3 : BP) ∣ k^3-k := bCubic a x
  have e : k^3 = 3*c+k := sub_eq_iff_eq_add.mp hc
  change _ ∣ bDelta t (n+2) k + bDelta t (n+1) (k+6)
  rw [bRec, bRec t n, bRec t n (k+6)]
  norm_num at hu hv hw
  rw [show k+8+8 = k+16 by ring, show k+8+6 = k+14 by ring,
    show k+6+8 = k+14 by ring, show k+6+6 = k+12 by ring,hu,hv,hw]
  refine ⟨(c+4*k^2+11*k)*((k+12)*u-(k+11)*v) +
    (-c-3*k^2-6*k+2)*((k+10)*v-(k+9)*w), ?_⟩
  linear_combination (3:BP)^r * ((k+12)*u-(k+11)*v-((k+10)*v-(k+9)*w)) * e

lemma bWalk (r t m : ℕ) (h : ∀ n ≥ m, bDiv r t n)
    (j n : ℕ) (hn : m < n) (a : ℤ) (x : BP) :
    (3 : BP)^(r+1) ∣ bDelta t (n+2*j) (3*x+C a) - bDelta t n (3*x+C a+12*j) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    let i := n+2*j-1
    have hi : m ≤ i := by unfold i; omega
    have e := bStep r t (i+1) (h _ (by omega)) a x
    have f := bStep r t i (h _ hi) (a+6) x
    have g := ih (a+12)
    rw [map_add,map_ofNat,← add_assoc] at f g
    rw [show 3*x+C a+6+6 = 3*x+C a+12 by ring] at f
    rw [show i+1+1 = i+2 by omega,show i+1+2 = n+2*(j+1) by omega] at e
    rw [show i+1 = n+2*j by omega] at f
    rw [show 3*x+C a+12+12*j = 3*x+C a+12*((j+1:ℕ):BP) by push_cast; ring] at g
    convert dvd_add (dvd_sub e f) g using 1
    ring

lemma bComp (n : ℕ) (p q : BP) : (bP n p).comp q = bP n (p.comp q) := by
  induction n generalizing p with
  | zero => simp [bP]
  | succ n ih =>
    simp only [bP,mul_comp,sub_comp,add_comp,ih]
    norm_num [show (4:BP) = C 4 by simp,show (3:BP) = C 3 by simp,
      show (6:BP) = C 6 by simp,show (8:BP) = C 8 by simp]

lemma bShift (r t n : ℕ) (k y : BP) (h : (3:BP)^r ∣ bDelta t n k)
    (hy : (3:BP) ∣ y) :
    (3:BP)^(r+1) ∣ bDelta t n (k.comp (X+y)) - bDelta t n k := by
  obtain ⟨q,hq⟩ := h
  have d : (3:BP) ∣ q.comp (X+y) - q := by
    clear hq
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_comp,add_sub_add_comm]
      exact dvd_add hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,← mul_sub]
      apply dvd_mul_of_dvd_right
      apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ n)
      simpa using hy
  have e := congrArg (fun p : BP => p.comp (X+y)) hq
  simp only [bDelta,sub_comp,bComp,mul_comp,pow_comp] at e
  norm_num [show (3:BP) = C 3 by simp] at e
  change bDelta t n (k.comp (X+y)) = _ at e
  rw [e,hq,← mul_sub,pow_succ]
  exact mul_dvd_mul_left _ d

lemma bBase (n : ℕ) (hn : 1 ≤ n) (k : BP) : (3:BP) ∣ bDelta 2 n k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    refine ⟨k*(5*k^2+70*k+213), ?_⟩
    norm_num [bDelta,bP]
    ring
  | succ n hn ih =>
    rw [bRec]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right (ih _) _)
      (dvd_mul_of_dvd_right (ih _) _)) _

lemma bBetter (r t m : ℕ) (h : ∀ n ≥ m, bDiv r t n)
    (j n : ℕ) (hj : 3 ∣ j) (hn : m < n) (a : ℤ) (x : BP) :
    (3 : BP)^(r+1) ∣ bDelta t (n+2*j) (3*x+C a) - bDelta t n (3*x+C a) := by
  have e := bWalk r t m h j n hn a X
  have d := bShift r t n (3*X+C a) (4*j) (h n hn.le a X)
    (dvd_mul_of_dvd_right (by obtain ⟨u,hu⟩ := hj; exact ⟨u, by simp [hu]⟩) _)
  simp only [add_comp,mul_comp,C_comp,X_comp,show (3:BP) = C 3 by simp] at d
  rw [show C (3:ℤ) = (3:BP) by simp] at d
  rw [show 3*(X+4*(j:BP))+C a = 3*X+C a+12*(j:BP) by ring] at d
  obtain ⟨q,hq⟩ := dvd_add e d
  rw [sub_add_sub_cancel] at hq
  have f := congrArg (fun p : BP => p.comp x) hq
  simp only [bDelta,sub_comp,bComp,mul_comp,pow_comp,add_comp,X_comp,C_comp,
    show (3:BP) = C 3 by simp] at f
  exact ⟨q.comp x, by simpa [bDelta] using f⟩

theorem bPower (r : ℕ) : ∀ n ≥ r+1, bDiv (r+1) (2*3^r) n := by
  induction r with
  | zero =>
    intro n hn a x
    simpa using bBase n hn (3*x+C a)
  | succ r ih =>
    intro n hn a x
    let t := 2*3^r
    let k := 3*x+C a
    have diff (i : ℕ) (hi : r+1 < i) :
        (3:BP)^(r+1+1) ∣ bDelta t (i+t) k - bDelta t i k := by
      cases r with
      | succ u =>
        exact bBetter _ _ _ ih (3^(u+1)) i (dvd_pow_self _ (by omega)) hi a x
      | zero =>
        have d := bShift 1 2 i X 12 (by simpa using bBase i (by omega) X)
          ⟨4, by ring⟩
        rw [X_comp] at d
        obtain ⟨q,hq⟩ := d
        have f := congrArg (fun p : BP => p.comp (3*x+C a)) hq
        simp only [bDelta,sub_comp,bComp,mul_comp,pow_comp,X_comp,add_comp,
          show (3:BP) = C 3 by simp, show (12:BP) = C 12 by simp,C_comp] at f
        have z : (3:BP)^2 ∣ bDelta 2 i (k+12) - bDelta 2 i k :=
          ⟨q.comp k, by simpa [bDelta,k] using f⟩
        have w := bWalk _ _ _ ih 1 i hi a x
        change (3:BP)^2 ∣ bDelta 2 (i+2) k - bDelta 2 i k
        simp only [pow_zero,mul_one,Nat.cast_one] at w
        change (3:BP)^2 ∣ bDelta 2 (i+2) k - bDelta 2 i (k+12) at w
        simpa only [sub_add_sub_cancel] using dvd_add w z
    obtain ⟨u,hu⟩ := diff n hn
    obtain ⟨v,hv⟩ := diff (n+t) (by omega)
    obtain ⟨w,hw⟩ := ih n (by omega) a x
    change bDelta t n k = _ at hw
    rw [show 2*3^(r+1) = t*3 by unfold t; ring]
    refine ⟨2*u+v+w,?_⟩
    change bDelta (t*3) n k = _
    unfold bDelta at hu hv hw ⊢
    rw [show n+t*3 = n+t+t+t by omega]
    linear_combination 2*hu + hv + 3*hw

lemma bConst (n : ℕ) (k : ℤ) : bP n (C k) = C (balaB n k) := by
  induction n generalizing k with
  | zero => simp [bP,balaB]
  | succ n ih =>
    rw [bP,balaB,show C k+8 = C (k+8) by simp,show C k+6 = C (k+6) by simp,ih,ih]
    simp

theorem balaThree (r n : ℕ) (hn : r+1 ≤ n) (k : ℤ) :
    (3:ℤ)^(r+1) ∣ balaB (n+2*3^r) k - balaB n k := by
  obtain ⟨q,hq⟩ := bPower r n hn k 0
  rw [mul_zero,zero_add,bDelta,bConst,bConst] at hq
  have e := congrArg (Polynomial.eval (0:ℤ)) hq
  simp only [eval_sub,eval_mul,eval_pow,eval_ofNat,eval_C] at e
  exact ⟨q.eval 0,e⟩

def bPeriod (N T : ℕ) := ∃ m : ℕ, ∀ n ≥ m, (N : ℤ) ∣ balaB (n+T) 1 - balaB n 1

lemma bMult {N T : ℕ} (h : bPeriod N T) (k : ℕ) : bPeriod N (T*k) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m, fun n hn => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    simpa only [sub_add_sub_cancel] using dvd_add (hm (n+T*k) (by omega)) ih

lemma bCRT {a b : ℕ} (hab : a.Coprime b) (ha : bPeriod a (Nat.totient a))
    (hb : bPeriod b (Nat.totient b)) : bPeriod (a*b) (Nat.totient (a*b)) := by
  rw [Nat.totient_mul hab]
  obtain ⟨u,hu⟩ := bMult ha (Nat.totient b)
  obtain ⟨v,hv⟩ := bMult hb (Nat.totient a)
  refine ⟨max u v,fun n hn => ?_⟩
  rw [Nat.cast_mul]
  rw [Nat.mul_comm (Nat.totient b)] at hv
  exact hab.isCoprime.mul_dvd (hu n (by omega)) (hv n (by omega))

theorem bAll (hz : ∀ d : ℕ, d.Coprime 6 → ∀ n ≥ d, (d:ℤ) ∣ balaB n 1)
    (N : ℕ) : bPeriod N (Nat.totient N) := by
  induction N using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0, by simp⟩
  | coprime a b _ _ hab ha hb => exact bCRT hab ha hb
  | prime_pow p r hp =>
    cases r with
    | zero => exact ⟨0, by simp⟩
    | succ r =>
      by_cases h2 : p = 2
      · subst p
        rw [Nat.totient_prime_pow_succ hp]
        exact ⟨0,fun n _ => by simpa using balaTwo n r⟩
      by_cases h3 : p = 3
      · subst p
        rw [Nat.totient_prime_pow_succ hp]
        exact ⟨r+1,fun n hn => by simpa [Nat.mul_comm] using balaThree r n hn 1⟩
      have hc : p.Coprime 6 := by
        rw [show 6 = 2*3 by rfl,Nat.coprime_mul_iff_right]
        exact ⟨(Nat.coprime_primes hp Nat.prime_two).mpr h2,
          (Nat.coprime_primes hp Nat.prime_three).mpr h3⟩
      have hd := hz _ (hc.pow_left (r+1))
      exact ⟨p^(r+1),fun n hn => dvd_sub (hd _ (by omega)) (hd n hn)⟩

def bSix : Subring ℚ where
  carrier := {q | ∃ (m : ℕ) (z : ℤ), q * 6^m = z}
  one_mem' := ⟨0,1,by norm_num⟩
  zero_mem' := ⟨0,0,by norm_num⟩
  add_mem' := by
    rintro a b ⟨i,u,hu⟩ ⟨j,v,hv⟩
    refine ⟨i+j,u*6^j+v*6^i,?_⟩
    push_cast
    rw [pow_add]
    linear_combination (6:ℚ)^j * hu + (6:ℚ)^i * hv
  neg_mem' := by
    rintro a ⟨i,u,hu⟩
    exact ⟨i,-u,by simp [hu]⟩
  mul_mem' := by
    rintro a b ⟨i,u,hu⟩ ⟨j,v,hv⟩
    refine ⟨i+j,u*v,?_⟩
    rw [pow_add,mul_mul_mul_comm,hu,hv,Int.cast_mul]

theorem bFromSeries (F : PowerSeries ℚ)
    (h : ∀ n, PowerSeries.coeff n F ∈ bSix)
    (he : ∀ n : ℕ, (balaB n 1 : ℚ) =
      ((2*n).factorial : ℚ) * PowerSeries.coeff (2*n) F)
    (N : ℕ) : bPeriod N (Nat.totient N) := by
  apply bAll
  intro d hd n hn
  obtain ⟨i,u,hu⟩ := h (2*n)
  have e : balaB n 1 * (6:ℤ)^i = ((2*n).factorial : ℤ)*u := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [he,mul_assoc,hu]
  have hp : 0 < d := by
    by_contra! h0
    have : d = 0 := by omega
    simp [this] at hd
  apply (hd.pow_right i).isCoprime.dvd_of_dvd_mul_right
  rw [Nat.cast_pow,Nat.cast_ofNat,e]
  apply dvd_mul_of_dvd_left
  exact_mod_cast Nat.dvd_factorial hp (show d ≤ 2*n by omega)

namespace BalaSeries
open PowerSeries
abbrev PS := PowerSeries ℚ

def low (n : ℕ) : Subring PS where
  carrier := {F | ∀ i < n, PowerSeries.coeff i F ∈ bSix}
  one_mem' := by
    intro i _
    rw [PowerSeries.coeff_one]
    split <;> simp
  zero_mem' := by intro i _; simp
  add_mem' := by
    intro F G h g i hi
    rw [map_add]
    exact bSix.add_mem (h i hi) (g i hi)
  neg_mem' := by
    intro F h i hi
    rw [map_neg]
    exact bSix.neg_mem (h i hi)
  mul_mem' := by
    intro F G h g i hi
    rw [PowerSeries.coeff_mul]
    apply bSix.sum_mem
    intro p hp
    simp at hp
    exact bSix.mul_mem (h _ (by omega)) (g _ (by omega))

lemma topMul (n : ℕ) (F G : PS) (hf : F ∈ low n) (hg : G ∈ low n)
    (f : PowerSeries.constantCoeff F = 0) (g : PowerSeries.constantCoeff G = 0) :
    PowerSeries.coeff n (F*G) ∈ bSix := by
  rw [PowerSeries.coeff_mul]
  apply bSix.sum_mem
  intro p hp
  simp at hp
  by_cases a : p.1 = 0
  · simp [a,PowerSeries.coeff_zero_eq_constantCoeff_apply,f]
  by_cases b : p.2 = 0
  · simp [b,PowerSeries.coeff_zero_eq_constantCoeff_apply,g]
  exact bSix.mul_mem (hf p.1 (by omega)) (hg p.2 (by omega))

theorem denominators (F : PS) (h : PowerSeries.constantCoeff F = 1)
    (he : (F^2-1)*(2*F^2+1)^2 = 9*PowerSeries.X^2*F^6) :
    ∀ n, PowerSeries.coeff n F ∈ bSix := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hf : F ∈ low n := ih
    have hx : PowerSeries.X ∈ low n := by
      intro i _
      rw [PowerSeries.coeff_X]
      split <;> simp
    let G := (F+1)*(2*F^2+1)^2-18
    have hg : G ∈ low n := by
      unfold G
      exact (low n).sub_mem ((low n).mul_mem ((low n).add_mem hf (low n).one_mem)
        ((low n).pow_mem ((low n).add_mem ((low n).mul_mem
          (natCast_mem (low n) 2) ((low n).pow_mem hf 2)) (low n).one_mem) 2))
        (natCast_mem (low n) 18)
    have d := topMul n (F-1) G ((low n).sub_mem hf (low n).one_mem) hg
      (by simp [h]) (by norm_num [G,h,map_ofNat])
    have e := topMul n PowerSeries.X (PowerSeries.X*F^6) hx
      ((low n).mul_mem hx ((low n).pow_mem hf 6)) (by simp) (by simp)
    have eq : 18*F = 18*1 + 9*(PowerSeries.X*(PowerSeries.X*F^6)) - (F-1)*G := by
      unfold G
      linear_combination he
    have u := congrArg (PowerSeries.coeff n) eq
    simp only [map_sub,map_add,PowerSeries.coeff_ofNat_mul] at u
    have ho : PowerSeries.coeff n (1:PS) ∈ bSix := (low (n+1)).one_mem n (by omega)
    have v := bSix.sub_mem (bSix.add_mem (bSix.mul_mem (natCast_mem bSix 18) ho)
      (bSix.mul_mem (natCast_mem bSix 9) e)) d
    simp only [Nat.cast_ofNat] at v
    rw [← u] at v
    have w : (1/18 : ℚ) ∈ bSix := ⟨2,2,by norm_num⟩
    convert bSix.mul_mem w v using 1
    ring

def integ (F : PS) : PS := PowerSeries.mk fun j =>
  match j with
  | 0 => 0
  | k+1 => PowerSeries.coeff k (F^4) / (k+1 : ℚ)

def ch (Z : PS) : PS := PowerSeries.C (1/2 : ℚ) *
  ((PowerSeries.exp ℚ).subst Z + (PowerSeries.exp ℚ).subst (-Z))

def sh (Z : PS) : PS := PowerSeries.C (1/2 : ℚ) *
  ((PowerSeries.exp ℚ).subst Z - (PowerSeries.exp ℚ).subst (-Z))

lemma intZero (F : PS) : (PowerSeries.constantCoeff (R := ℚ)) (integ F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, integ, PowerSeries.coeff_mk]

lemma dInt (F : PS) : (PowerSeries.derivative (R := ℚ)) (integ F) = F^4 := by
  ext n
  rw [PowerSeries.coeff_derivative,integ,PowerSeries.coeff_mk]
  exact div_mul_cancel₀ _ (by positivity)

lemma system (F : PS) (hf : F = ch (integ F)) :
    (PowerSeries.constantCoeff (R := ℚ)) (sh (integ F)) = 0 ∧ (PowerSeries.derivative (R := ℚ)) F = sh (integ F) * F^4 ∧ (PowerSeries.derivative (R := ℚ)) (sh (integ F)) = F^5 := by
  have z := intZero F
  have w : (PowerSeries.constantCoeff (R := ℚ)) (-(integ F)) = 0 := by simp [z]
  have e := PowerSeries.HasSubst.of_constantCoeff_zero' z
  have l := PowerSeries.HasSubst.of_constantCoeff_zero' w
  refine ⟨?_,?_,?_⟩
  · unfold sh
    rw [map_mul,map_sub]
    have t : (PowerSeries.constantCoeff (R := ℚ)) ((PowerSeries.exp ℚ).subst (integ F)) =
        (PowerSeries.constantCoeff (R := ℚ)) ((PowerSeries.exp ℚ).subst (-(integ F))) :=
      (PowerSeries.constantCoeff_subst_of_constantCoeff_zero z (PowerSeries.exp ℚ)).trans
        (PowerSeries.constantCoeff_subst_of_constantCoeff_zero w (PowerSeries.exp ℚ)).symm
    rw [t,sub_self,mul_zero]
  · calc
      (PowerSeries.derivative (R := ℚ)) F = (PowerSeries.derivative (R := ℚ)) (ch (integ F)) := congrArg (PowerSeries.derivative (R := ℚ)) hf
      _ = _ := by
        unfold ch sh
        rw [Derivation.leibniz, PowerSeries.derivative_C, map_add,
          PowerSeries.derivative_subst e,PowerSeries.derivative_subst l,
          PowerSeries.derivative_exp,map_neg,dInt]
        simp only [smul_eq_mul]
        ring
  · unfold sh
    rw [Derivation.leibniz,PowerSeries.derivative_C,map_sub,
      PowerSeries.derivative_subst e,PowerSeries.derivative_subst l,
      PowerSeries.derivative_exp,map_neg,dInt]
    simp only [smul_eq_mul]
    unfold ch at hf
    linear_combination -F^4 * hf

lemma linearZero (Y A : PS) (h0 : (PowerSeries.constantCoeff (R := ℚ)) Y = 0) (h : (PowerSeries.derivative (R := ℚ)) Y = A*Y) : Y = 0 := by
  suffices ∀ n, PowerSeries.coeff n Y = 0 by
    ext n
    simp [this]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (PowerSeries.coeff_zero_eq_constantCoeff_apply Y).trans h0
    | succ n =>
      have eq := congrArg (PowerSeries.coeff n) h
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at eq
      apply (mul_eq_zero.mp (eq.trans (Finset.sum_eq_zero ?_))).resolve_right (by positivity)
      intro p hp
      simp at hp
      rw [ih p.2 (by omega),mul_zero]

lemma hyp (F S : PS) (f : (PowerSeries.constantCoeff (R := ℚ)) F = 1) (s : (PowerSeries.constantCoeff (R := ℚ)) S = 0)
    (df : (PowerSeries.derivative (R := ℚ)) F = S * F^4) (ds : (PowerSeries.derivative (R := ℚ)) S = F^5) : F^2-S^2 = 1 := by
  apply PowerSeries.derivative.ext
  · rw [map_sub,PowerSeries.derivative_pow,PowerSeries.derivative_pow,df,ds,
      PowerSeries.derivative_one]
    norm_num
    ring
  · simp [f,s]

theorem algebraic (F S : PS) (f : (PowerSeries.constantCoeff (R := ℚ)) F = 1) (s : (PowerSeries.constantCoeff (R := ℚ)) S = 0)
    (df : (PowerSeries.derivative (R := ℚ)) F = S * F^4) (ds : (PowerSeries.derivative (R := ℚ)) S = F^5) :
    (F^2-1)*(2*F^2+1)^2 = 9*(PowerSeries.X : PS)^2*F^6 := by
  have q := hyp F S f s df ds
  have z : S*(2*F^2+1)-3*(PowerSeries.X : PS)*F^3 = 0 := by
    apply linearZero _ (3*S*F^3)
    · simp [s,map_ofNat]
    · simp only [map_sub, map_add, Derivation.leibniz, PowerSeries.derivative_pow,
        PowerSeries.derivative_one, PowerSeries.derivative_X, smul_eq_mul,df,ds,
        show (PowerSeries.derivative (R := ℚ)) 2 = 0 by rw [show (2:PS) = 1+1 by norm_num, map_add,PowerSeries.derivative_one,zero_add],
        show (PowerSeries.derivative (R := ℚ)) 3 = 0 by rw [show (3:PS) = 1+1+1 by norm_num,map_add,map_add,
          PowerSeries.derivative_one,zero_add,zero_add]]
      norm_num
      linear_combination (2*F^5+3*F^3) * q
  rw [show F^2-1 = S^2 by linear_combination q, ← mul_pow, sub_eq_zero.mp z]
  ring

theorem sourceDenom (F : PS) (f : (PowerSeries.constantCoeff (R := ℚ)) F = 1) (hf : F = ch (integ F)) :
    ∀ n, PowerSeries.coeff n F ∈ bSix := by
  obtain ⟨s,df,ds⟩ := system F hf
  exact denominators F f (algebraic F _ f s df ds)

lemma second (F S : PS) (df : (PowerSeries.derivative (R := ℚ)) F = S * F^4) (ds : (PowerSeries.derivative (R := ℚ)) S = F^5)
    (q : F^2-S^2 = 1) (k : ℕ) :
    (PowerSeries.derivative (R := ℚ)) ((PowerSeries.derivative (R := ℚ)) (F^k)) = k * (((k+4:ℕ):PS)*F^(k+8) - ((k+3:ℕ):PS)*F^(k+6)) := by
  have first (j : ℕ) : (PowerSeries.derivative (R := ℚ)) (F^j) = j * (S * F^(j+3)) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [PowerSeries.derivative_pow,df,Nat.add_sub_cancel,pow_add F (j+1),pow_succ]
      ring
  have dn : (PowerSeries.derivative (R := ℚ)) (k : PS) = 0 := by
    rw [← map_natCast (PowerSeries.C : ℚ →+* PS)]
    exact PowerSeries.derivative_C
  rw [first,Derivation.leibniz,dn,Derivation.leibniz,ds,first]
  simp only [smul_eq_mul,Nat.cast_add,Nat.cast_ofNat,pow_add]
  linear_combination -(k:PS)*((k:PS)+3)*F^k*F^6*q

theorem recurrence (F : PS) (f : (PowerSeries.constantCoeff (R := ℚ)) F = 1) (hf : F = ch (integ F)) (n k : ℕ) :
    (PowerSeries.constantCoeff (R := ℚ)) ((PowerSeries.derivative (R := ℚ))^[2*n] (F^k)) = (balaB n k : ℚ) := by
  obtain ⟨s,df,ds⟩ := system F hf
  have e := second F _ df ds (hyp F _ f s df ds)
  induction n generalizing k with
  | zero => simp [balaB,f]
  | succ n ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply,Function.iterate_succ_apply',
      Function.iterate_one,e,PowerSeries.constantCoeff_iterate_derivative,
      PowerSeries.coeff_natCast_mul,map_sub,PowerSeries.coeff_natCast_mul,
      PowerSeries.coeff_natCast_mul,balaB]
    have u := ih (k+8)
    have v := ih (k+6)
    rw [PowerSeries.constantCoeff_iterate_derivative] at u v
    push_cast at u v ⊢
    linear_combination (k:ℚ)*(k+4)*u - (k:ℚ)*(k+3)*v

theorem sourceCoeff (F : PS) (f : (PowerSeries.constantCoeff (R := ℚ)) F = 1) (hf : F = ch (integ F)) (n : ℕ) :
    (balaB n 1 : ℚ) = ((2*n).factorial : ℚ) * PowerSeries.coeff (2*n) F := by
  simpa only [Nat.cast_one,pow_one,PowerSeries.constantCoeff_iterate_derivative]
    using (recurrence F f hf n 1).symm

def agree (n : ℕ) (F G : PS) := ∀ i < n, PowerSeries.coeff i F = PowerSeries.coeff i G

lemma agreePow {n : ℕ} {F G : PS} (h : agree n F G) (k : ℕ) :
    agree n (F^k) (G^k) := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    rw [pow_succ,pow_succ,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    simp at hp
    rw [ih p.1 (by omega),h p.2 (by omega)]

lemma agreeSub {n : ℕ} {F G : PS} (h : agree n F G) (f : (PowerSeries.constantCoeff (R := ℚ)) F = 0)
    (g : (PowerSeries.constantCoeff (R := ℚ)) G = 0) (A : PS) : agree n (A.subst F) (A.subst G) := by
  intro i hi
  rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' f),
      PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' g)]
  apply congrArg finsum
  funext k
  rw [agreePow h k i hi]

def step (F : PS) := ch (integ F)

lemma contract {n : ℕ} {F G : PS} (h : agree n F G) :
    agree (n+1) (step F) (step G) := by
  have u : agree (n+1) (integ F) (integ G) := by
    intro i hi
    rw [integ,integ,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    cases i with
    | zero => rfl
    | succ i => simp [agreePow h 4 i (by omega)]
  have v : agree (n+1) (-integ F) (-integ G) := by
    intro i hi
    rw [map_neg,map_neg,u i hi]
  intro i hi
  unfold step ch
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,map_add,map_add,
    agreeSub u (intZero F) (intZero G) _ i hi,
    agreeSub v (by simp [intZero]) (by simp [intZero]) _ i hi]

lemma stable (n : ℕ) (F G : PS) : agree n (step^[n] F) (step^[n] G) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact contract ih

theorem existsSeries : ∃ F : PS, (PowerSeries.constantCoeff (R := ℚ)) F = 1 ∧ F = ch (integ F) := by
  let F : PS := PowerSeries.mk fun j => PowerSeries.coeff j (step^[j+1] 0)
  have a (n : ℕ) : agree n F (step^[n] 0) := by
    intro i hi
    unfold F
    rw [PowerSeries.coeff_mk]
    have t := stable (i+1) 0 (step^[n-(i+1)] 0) i (by omega)
    rw [← Function.iterate_add_apply,show i+1+(n-(i+1)) = n by omega] at t
    exact t
  have eq : F = step F := by
    ext n
    have t := contract (a n) n (by omega)
    have u := a (n+1) n (by omega)
    rw [Function.iterate_succ_apply'] at u
    exact u.trans t.symm
  refine ⟨F,?_,eq⟩
  have z (U : PS) (hu : (PowerSeries.constantCoeff (R := ℚ)) U = 0) : (PowerSeries.constantCoeff (R := ℚ)) ((PowerSeries.exp ℚ).subst U) = 1 := by
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu (PowerSeries.exp ℚ)).trans
      (by simp [PowerSeries.constantCoeff_exp])
  conv => lhs; rw [eq]
  unfold step ch
  rw [map_mul,map_add,z _ (intZero F),z _ (by simp [intZero])]
  norm_num

end BalaSeries
end
