module
public import Conjectures.Erdos.P931.LowerEndpointTables

/-!
# Actual finite interpolation exclusions for the lower endpoint

Use the interpolation functional in the frozen manuscript, with exactly
the existing 104 bounds and their nodes. Its evaluation identity can be
checked on the reflected monomials of degree at most floor(2L/q);
linearity then applies it to an arbitrary actual symmetric trace. This
is not enumeration of curve degrees or polynomials. All coefficients
and all intermediate checks are rational. Negative interpolation terms
are discarded only after applying the proved node nonnegativity.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

def interpolationMagnitude (q L j : ℕ) : ℚ :=
  (((lowerNodes q L).filter (fun k => decide (k ≠ j))).map
    (interpolationFactor L j)).prod

def interpolationSignWeight (q L j : ℕ) : ℚ :=
  if (j-(L/2-L/q))%2=0 then interpolationMagnitude q L j
  else -interpolationMagnitude q L j

def interpolationPositiveWeight (q L j : ℕ) : ℚ :=
  if (j-(L/2-L/q))%2=0 then interpolationMagnitude q L j / (binom L j:ℚ)^2
  else 0

def reflectedPower (L j n : ℕ) : ℚ :=
  ((j:ℚ)^n+((L-j:ℕ):ℚ)^n)/2

def interpolationFunctional (q L : ℕ) (f : ℕ→ℚ) : ℚ :=
  ((lowerNodes q L).map (fun j => interpolationSignWeight q L j * f j)).sum

def interpolationMomentsCheck (q L : ℕ) : Bool :=
  let ws := (lowerNodes q L).map (fun j => (j,interpolationSignWeight q L j))
  (List.range (2*L/q+1)).all (fun n =>
    decide ((ws.map (fun p => p.2*reflectedPower L p.1 n)).sum = reflectedPower L 0 n))

private theorem interpolationMoments_3_10_L10 : interpolationMomentsCheck 3 10 = true := by decide +kernel

private theorem interpolationMoments_3_10_L11 : interpolationMomentsCheck 3 11 = true := by decide +kernel

private theorem interpolationMoments_3_10_L12 : interpolationMomentsCheck 3 12 = true := by decide +kernel

private theorem interpolationMoments_3_10_L13 : interpolationMomentsCheck 3 13 = true := by decide +kernel

private theorem interpolationMoments_3_10_L14 : interpolationMomentsCheck 3 14 = true := by decide +kernel

private theorem interpolationMoments_3_10 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (10+d))=true := by
  change (interpolationMomentsCheck 3 10 && (interpolationMomentsCheck 3 11 && (interpolationMomentsCheck 3 12 && (interpolationMomentsCheck 3 13 && (interpolationMomentsCheck 3 14 && true))))) = true
  simp only [interpolationMoments_3_10_L10, interpolationMoments_3_10_L11, interpolationMoments_3_10_L12, interpolationMoments_3_10_L13, interpolationMoments_3_10_L14, Bool.true_and]

private theorem interpolationMoments_3_15_L15 : interpolationMomentsCheck 3 15 = true := by decide +kernel

private theorem interpolationMoments_3_15_L16 : interpolationMomentsCheck 3 16 = true := by decide +kernel

private theorem interpolationMoments_3_15_L17 : interpolationMomentsCheck 3 17 = true := by decide +kernel

private theorem interpolationMoments_3_15_L18 : interpolationMomentsCheck 3 18 = true := by decide +kernel

private theorem interpolationMoments_3_15_L19 : interpolationMomentsCheck 3 19 = true := by decide +kernel

private theorem interpolationMoments_3_15 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (15+d))=true := by
  change (interpolationMomentsCheck 3 15 && (interpolationMomentsCheck 3 16 && (interpolationMomentsCheck 3 17 && (interpolationMomentsCheck 3 18 && (interpolationMomentsCheck 3 19 && true))))) = true
  simp only [interpolationMoments_3_15_L15, interpolationMoments_3_15_L16, interpolationMoments_3_15_L17, interpolationMoments_3_15_L18, interpolationMoments_3_15_L19, Bool.true_and]

private theorem interpolationMoments_3_20_L20 : interpolationMomentsCheck 3 20 = true := by decide +kernel

private theorem interpolationMoments_3_20_L21 : interpolationMomentsCheck 3 21 = true := by decide +kernel

private theorem interpolationMoments_3_20_L22 : interpolationMomentsCheck 3 22 = true := by decide +kernel

private theorem interpolationMoments_3_20_L23 : interpolationMomentsCheck 3 23 = true := by decide +kernel

private theorem interpolationMoments_3_20_L24 : interpolationMomentsCheck 3 24 = true := by decide +kernel

private theorem interpolationMoments_3_20 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (20+d))=true := by
  change (interpolationMomentsCheck 3 20 && (interpolationMomentsCheck 3 21 && (interpolationMomentsCheck 3 22 && (interpolationMomentsCheck 3 23 && (interpolationMomentsCheck 3 24 && true))))) = true
  simp only [interpolationMoments_3_20_L20, interpolationMoments_3_20_L21, interpolationMoments_3_20_L22, interpolationMoments_3_20_L23, interpolationMoments_3_20_L24, Bool.true_and]

private theorem interpolationMoments_3_25_L25 : interpolationMomentsCheck 3 25 = true := by decide +kernel

private theorem interpolationMoments_3_25_L26 : interpolationMomentsCheck 3 26 = true := by decide +kernel

private theorem interpolationMoments_3_25_L27 : interpolationMomentsCheck 3 27 = true := by decide +kernel

private theorem interpolationMoments_3_25_L28 : interpolationMomentsCheck 3 28 = true := by decide +kernel

private theorem interpolationMoments_3_25_L29 : interpolationMomentsCheck 3 29 = true := by decide +kernel

private theorem interpolationMoments_3_25 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (25+d))=true := by
  change (interpolationMomentsCheck 3 25 && (interpolationMomentsCheck 3 26 && (interpolationMomentsCheck 3 27 && (interpolationMomentsCheck 3 28 && (interpolationMomentsCheck 3 29 && true))))) = true
  simp only [interpolationMoments_3_25_L25, interpolationMoments_3_25_L26, interpolationMoments_3_25_L27, interpolationMoments_3_25_L28, interpolationMoments_3_25_L29, Bool.true_and]

private theorem interpolationMoments_3_30_L30 : interpolationMomentsCheck 3 30 = true := by decide +kernel

private theorem interpolationMoments_3_30_L31 : interpolationMomentsCheck 3 31 = true := by decide +kernel

private theorem interpolationMoments_3_30_L32 : interpolationMomentsCheck 3 32 = true := by decide +kernel

private theorem interpolationMoments_3_30_L33 : interpolationMomentsCheck 3 33 = true := by decide +kernel

private theorem interpolationMoments_3_30_L34 : interpolationMomentsCheck 3 34 = true := by decide +kernel

private theorem interpolationMoments_3_30 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (30+d))=true := by
  change (interpolationMomentsCheck 3 30 && (interpolationMomentsCheck 3 31 && (interpolationMomentsCheck 3 32 && (interpolationMomentsCheck 3 33 && (interpolationMomentsCheck 3 34 && true))))) = true
  simp only [interpolationMoments_3_30_L30, interpolationMoments_3_30_L31, interpolationMoments_3_30_L32, interpolationMoments_3_30_L33, interpolationMoments_3_30_L34, Bool.true_and]

private theorem interpolationMoments_3_35_L35 : interpolationMomentsCheck 3 35 = true := by decide +kernel

private theorem interpolationMoments_3_35_L36 : interpolationMomentsCheck 3 36 = true := by decide +kernel

private theorem interpolationMoments_3_35_L37 : interpolationMomentsCheck 3 37 = true := by decide +kernel

private theorem interpolationMoments_3_35_L38 : interpolationMomentsCheck 3 38 = true := by decide +kernel

private theorem interpolationMoments_3_35_L39 : interpolationMomentsCheck 3 39 = true := by decide +kernel

private theorem interpolationMoments_3_35 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (35+d))=true := by
  change (interpolationMomentsCheck 3 35 && (interpolationMomentsCheck 3 36 && (interpolationMomentsCheck 3 37 && (interpolationMomentsCheck 3 38 && (interpolationMomentsCheck 3 39 && true))))) = true
  simp only [interpolationMoments_3_35_L35, interpolationMoments_3_35_L36, interpolationMoments_3_35_L37, interpolationMoments_3_35_L38, interpolationMoments_3_35_L39, Bool.true_and]

private theorem interpolationMoments_3_40_L40 : interpolationMomentsCheck 3 40 = true := by decide +kernel

private theorem interpolationMoments_3_40_L41 : interpolationMomentsCheck 3 41 = true := by decide +kernel

private theorem interpolationMoments_3_40_L42 : interpolationMomentsCheck 3 42 = true := by decide +kernel

private theorem interpolationMoments_3_40_L43 : interpolationMomentsCheck 3 43 = true := by decide +kernel

private theorem interpolationMoments_3_40_L44 : interpolationMomentsCheck 3 44 = true := by decide +kernel

private theorem interpolationMoments_3_40 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (40+d))=true := by
  change (interpolationMomentsCheck 3 40 && (interpolationMomentsCheck 3 41 && (interpolationMomentsCheck 3 42 && (interpolationMomentsCheck 3 43 && (interpolationMomentsCheck 3 44 && true))))) = true
  simp only [interpolationMoments_3_40_L40, interpolationMoments_3_40_L41, interpolationMoments_3_40_L42, interpolationMoments_3_40_L43, interpolationMoments_3_40_L44, Bool.true_and]

private theorem interpolationMoments_3_45_L45 : interpolationMomentsCheck 3 45 = true := by decide +kernel

private theorem interpolationMoments_3_45_L46 : interpolationMomentsCheck 3 46 = true := by decide +kernel

private theorem interpolationMoments_3_45_L47 : interpolationMomentsCheck 3 47 = true := by decide +kernel

private theorem interpolationMoments_3_45_L48 : interpolationMomentsCheck 3 48 = true := by decide +kernel

private theorem interpolationMoments_3_45_L49 : interpolationMomentsCheck 3 49 = true := by decide +kernel

private theorem interpolationMoments_3_45 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (45+d))=true := by
  change (interpolationMomentsCheck 3 45 && (interpolationMomentsCheck 3 46 && (interpolationMomentsCheck 3 47 && (interpolationMomentsCheck 3 48 && (interpolationMomentsCheck 3 49 && true))))) = true
  simp only [interpolationMoments_3_45_L45, interpolationMoments_3_45_L46, interpolationMoments_3_45_L47, interpolationMoments_3_45_L48, interpolationMoments_3_45_L49, Bool.true_and]

private theorem interpolationMoments_3_50_L50 : interpolationMomentsCheck 3 50 = true := by decide +kernel

private theorem interpolationMoments_3_50_L51 : interpolationMomentsCheck 3 51 = true := by decide +kernel

private theorem interpolationMoments_3_50_L52 : interpolationMomentsCheck 3 52 = true := by decide +kernel

private theorem interpolationMoments_3_50_L53 : interpolationMomentsCheck 3 53 = true := by decide +kernel

private theorem interpolationMoments_3_50_L54 : interpolationMomentsCheck 3 54 = true := by decide +kernel

private theorem interpolationMoments_3_50 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (50+d))=true := by
  change (interpolationMomentsCheck 3 50 && (interpolationMomentsCheck 3 51 && (interpolationMomentsCheck 3 52 && (interpolationMomentsCheck 3 53 && (interpolationMomentsCheck 3 54 && true))))) = true
  simp only [interpolationMoments_3_50_L50, interpolationMoments_3_50_L51, interpolationMoments_3_50_L52, interpolationMoments_3_50_L53, interpolationMoments_3_50_L54, Bool.true_and]

private theorem interpolationMoments_3_55_L55 : interpolationMomentsCheck 3 55 = true := by decide +kernel

private theorem interpolationMoments_3_55_L56 : interpolationMomentsCheck 3 56 = true := by decide +kernel

private theorem interpolationMoments_3_55_L57 : interpolationMomentsCheck 3 57 = true := by decide +kernel

private theorem interpolationMoments_3_55_L58 : interpolationMomentsCheck 3 58 = true := by decide +kernel

private theorem interpolationMoments_3_55_L59 : interpolationMomentsCheck 3 59 = true := by decide +kernel

private theorem interpolationMoments_3_55 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 3 (55+d))=true := by
  change (interpolationMomentsCheck 3 55 && (interpolationMomentsCheck 3 56 && (interpolationMomentsCheck 3 57 && (interpolationMomentsCheck 3 58 && (interpolationMomentsCheck 3 59 && true))))) = true
  simp only [interpolationMoments_3_55_L55, interpolationMoments_3_55_L56, interpolationMoments_3_55_L57, interpolationMoments_3_55_L58, interpolationMoments_3_55_L59, Bool.true_and]

private theorem interpolationMoments_4_10_L10 : interpolationMomentsCheck 4 10 = true := by decide +kernel

private theorem interpolationMoments_4_10_L11 : interpolationMomentsCheck 4 11 = true := by decide +kernel

private theorem interpolationMoments_4_10_L12 : interpolationMomentsCheck 4 12 = true := by decide +kernel

private theorem interpolationMoments_4_10_L13 : interpolationMomentsCheck 4 13 = true := by decide +kernel

private theorem interpolationMoments_4_10_L14 : interpolationMomentsCheck 4 14 = true := by decide +kernel

private theorem interpolationMoments_4_10 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 4 (10+d))=true := by
  change (interpolationMomentsCheck 4 10 && (interpolationMomentsCheck 4 11 && (interpolationMomentsCheck 4 12 && (interpolationMomentsCheck 4 13 && (interpolationMomentsCheck 4 14 && true))))) = true
  simp only [interpolationMoments_4_10_L10, interpolationMoments_4_10_L11, interpolationMoments_4_10_L12, interpolationMoments_4_10_L13, interpolationMoments_4_10_L14, Bool.true_and]

private theorem interpolationMoments_4_15_L15 : interpolationMomentsCheck 4 15 = true := by decide +kernel

private theorem interpolationMoments_4_15_L16 : interpolationMomentsCheck 4 16 = true := by decide +kernel

private theorem interpolationMoments_4_15_L17 : interpolationMomentsCheck 4 17 = true := by decide +kernel

private theorem interpolationMoments_4_15_L18 : interpolationMomentsCheck 4 18 = true := by decide +kernel

private theorem interpolationMoments_4_15_L19 : interpolationMomentsCheck 4 19 = true := by decide +kernel

private theorem interpolationMoments_4_15 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 4 (15+d))=true := by
  change (interpolationMomentsCheck 4 15 && (interpolationMomentsCheck 4 16 && (interpolationMomentsCheck 4 17 && (interpolationMomentsCheck 4 18 && (interpolationMomentsCheck 4 19 && true))))) = true
  simp only [interpolationMoments_4_15_L15, interpolationMoments_4_15_L16, interpolationMoments_4_15_L17, interpolationMoments_4_15_L18, interpolationMoments_4_15_L19, Bool.true_and]

private theorem interpolationMoments_4_20_L20 : interpolationMomentsCheck 4 20 = true := by decide +kernel

private theorem interpolationMoments_4_20_L21 : interpolationMomentsCheck 4 21 = true := by decide +kernel

private theorem interpolationMoments_4_20_L22 : interpolationMomentsCheck 4 22 = true := by decide +kernel

private theorem interpolationMoments_4_20_L23 : interpolationMomentsCheck 4 23 = true := by decide +kernel

private theorem interpolationMoments_4_20_L24 : interpolationMomentsCheck 4 24 = true := by decide +kernel

private theorem interpolationMoments_4_20 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 4 (20+d))=true := by
  change (interpolationMomentsCheck 4 20 && (interpolationMomentsCheck 4 21 && (interpolationMomentsCheck 4 22 && (interpolationMomentsCheck 4 23 && (interpolationMomentsCheck 4 24 && true))))) = true
  simp only [interpolationMoments_4_20_L20, interpolationMoments_4_20_L21, interpolationMoments_4_20_L22, interpolationMoments_4_20_L23, interpolationMoments_4_20_L24, Bool.true_and]

private theorem interpolationMoments_4_25_L25 : interpolationMomentsCheck 4 25 = true := by decide +kernel

private theorem interpolationMoments_4_25_L26 : interpolationMomentsCheck 4 26 = true := by decide +kernel

private theorem interpolationMoments_4_25_L27 : interpolationMomentsCheck 4 27 = true := by decide +kernel

private theorem interpolationMoments_4_25 :
    (List.range 3).all (fun d=>interpolationMomentsCheck 4 (25+d))=true := by
  change (interpolationMomentsCheck 4 25 && (interpolationMomentsCheck 4 26 && (interpolationMomentsCheck 4 27 && true))) = true
  simp only [interpolationMoments_4_25_L25, interpolationMoments_4_25_L26, interpolationMoments_4_25_L27, Bool.true_and]

private theorem interpolationMoments_5_10_L10 : interpolationMomentsCheck 5 10 = true := by decide +kernel

private theorem interpolationMoments_5_10_L11 : interpolationMomentsCheck 5 11 = true := by decide +kernel

private theorem interpolationMoments_5_10_L12 : interpolationMomentsCheck 5 12 = true := by decide +kernel

private theorem interpolationMoments_5_10_L13 : interpolationMomentsCheck 5 13 = true := by decide +kernel

private theorem interpolationMoments_5_10_L14 : interpolationMomentsCheck 5 14 = true := by decide +kernel

private theorem interpolationMoments_5_10 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 5 (10+d))=true := by
  change (interpolationMomentsCheck 5 10 && (interpolationMomentsCheck 5 11 && (interpolationMomentsCheck 5 12 && (interpolationMomentsCheck 5 13 && (interpolationMomentsCheck 5 14 && true))))) = true
  simp only [interpolationMoments_5_10_L10, interpolationMoments_5_10_L11, interpolationMoments_5_10_L12, interpolationMoments_5_10_L13, interpolationMoments_5_10_L14, Bool.true_and]

private theorem interpolationMoments_5_15_L15 : interpolationMomentsCheck 5 15 = true := by decide +kernel

private theorem interpolationMoments_5_15_L16 : interpolationMomentsCheck 5 16 = true := by decide +kernel

private theorem interpolationMoments_5_15_L17 : interpolationMomentsCheck 5 17 = true := by decide +kernel

private theorem interpolationMoments_5_15_L18 : interpolationMomentsCheck 5 18 = true := by decide +kernel

private theorem interpolationMoments_5_15_L19 : interpolationMomentsCheck 5 19 = true := by decide +kernel

private theorem interpolationMoments_5_15 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 5 (15+d))=true := by
  change (interpolationMomentsCheck 5 15 && (interpolationMomentsCheck 5 16 && (interpolationMomentsCheck 5 17 && (interpolationMomentsCheck 5 18 && (interpolationMomentsCheck 5 19 && true))))) = true
  simp only [interpolationMoments_5_15_L15, interpolationMoments_5_15_L16, interpolationMoments_5_15_L17, interpolationMoments_5_15_L18, interpolationMoments_5_15_L19, Bool.true_and]

private theorem interpolationMoments_5_20_L20 : interpolationMomentsCheck 5 20 = true := by decide +kernel

private theorem interpolationMoments_5_20_L21 : interpolationMomentsCheck 5 21 = true := by decide +kernel

private theorem interpolationMoments_5_20 :
    (List.range 2).all (fun d=>interpolationMomentsCheck 5 (20+d))=true := by
  change (interpolationMomentsCheck 5 20 && (interpolationMomentsCheck 5 21 && true)) = true
  simp only [interpolationMoments_5_20_L20, interpolationMoments_5_20_L21, Bool.true_and]

private theorem interpolationMoments_6_12_L12 : interpolationMomentsCheck 6 12 = true := by decide +kernel

private theorem interpolationMoments_6_12_L13 : interpolationMomentsCheck 6 13 = true := by decide +kernel

private theorem interpolationMoments_6_12_L14 : interpolationMomentsCheck 6 14 = true := by decide +kernel

private theorem interpolationMoments_6_12_L15 : interpolationMomentsCheck 6 15 = true := by decide +kernel

private theorem interpolationMoments_6_12_L16 : interpolationMomentsCheck 6 16 = true := by decide +kernel

private theorem interpolationMoments_6_12 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 6 (12+d))=true := by
  change (interpolationMomentsCheck 6 12 && (interpolationMomentsCheck 6 13 && (interpolationMomentsCheck 6 14 && (interpolationMomentsCheck 6 15 && (interpolationMomentsCheck 6 16 && true))))) = true
  simp only [interpolationMoments_6_12_L12, interpolationMoments_6_12_L13, interpolationMoments_6_12_L14, interpolationMoments_6_12_L15, interpolationMoments_6_12_L16, Bool.true_and]

private theorem interpolationMoments_6_17_L17 : interpolationMomentsCheck 6 17 = true := by decide +kernel

private theorem interpolationMoments_6_17_L18 : interpolationMomentsCheck 6 18 = true := by decide +kernel

private theorem interpolationMoments_6_17_L19 : interpolationMomentsCheck 6 19 = true := by decide +kernel

private theorem interpolationMoments_6_17 :
    (List.range 3).all (fun d=>interpolationMomentsCheck 6 (17+d))=true := by
  change (interpolationMomentsCheck 6 17 && (interpolationMomentsCheck 6 18 && (interpolationMomentsCheck 6 19 && true))) = true
  simp only [interpolationMoments_6_17_L17, interpolationMoments_6_17_L18, interpolationMoments_6_17_L19, Bool.true_and]

private theorem interpolationMoments_7_14_L14 : interpolationMomentsCheck 7 14 = true := by decide +kernel

private theorem interpolationMoments_7_14_L15 : interpolationMomentsCheck 7 15 = true := by decide +kernel

private theorem interpolationMoments_7_14_L16 : interpolationMomentsCheck 7 16 = true := by decide +kernel

private theorem interpolationMoments_7_14_L17 : interpolationMomentsCheck 7 17 = true := by decide +kernel

private theorem interpolationMoments_7_14_L18 : interpolationMomentsCheck 7 18 = true := by decide +kernel

private theorem interpolationMoments_7_14 :
    (List.range 5).all (fun d=>interpolationMomentsCheck 7 (14+d))=true := by
  change (interpolationMomentsCheck 7 14 && (interpolationMomentsCheck 7 15 && (interpolationMomentsCheck 7 16 && (interpolationMomentsCheck 7 17 && (interpolationMomentsCheck 7 18 && true))))) = true
  simp only [interpolationMoments_7_14_L14, interpolationMoments_7_14_L15, interpolationMoments_7_14_L16, interpolationMoments_7_14_L17, interpolationMoments_7_14_L18, Bool.true_and]

private theorem interpolationMoments_7_19_L19 : interpolationMomentsCheck 7 19 = true := by decide +kernel

private theorem interpolationMoments_7_19 :
    (List.range 1).all (fun d=>interpolationMomentsCheck 7 (19+d))=true := by
  change (interpolationMomentsCheck 7 19 && true) = true
  simp only [interpolationMoments_7_19_L19, Bool.true_and]

private theorem interpolationMoments_8_16_L16 : interpolationMomentsCheck 8 16 = true := by decide +kernel

private theorem interpolationMoments_8_16_L17 : interpolationMomentsCheck 8 17 = true := by decide +kernel

private theorem interpolationMoments_8_16_L18 : interpolationMomentsCheck 8 18 = true := by decide +kernel

private theorem interpolationMoments_8_16_L19 : interpolationMomentsCheck 8 19 = true := by decide +kernel

private theorem interpolationMoments_8_16 :
    (List.range 4).all (fun d=>interpolationMomentsCheck 8 (16+d))=true := by
  change (interpolationMomentsCheck 8 16 && (interpolationMomentsCheck 8 17 && (interpolationMomentsCheck 8 18 && (interpolationMomentsCheck 8 19 && true)))) = true
  simp only [interpolationMoments_8_16_L16, interpolationMoments_8_16_L17, interpolationMoments_8_16_L18, interpolationMoments_8_16_L19, Bool.true_and]

private theorem interpolationMoments_9_18_L18 : interpolationMomentsCheck 9 18 = true := by decide +kernel

private theorem interpolationMoments_9_18_L19 : interpolationMomentsCheck 9 19 = true := by decide +kernel

private theorem interpolationMoments_9_18_L20 : interpolationMomentsCheck 9 20 = true := by decide +kernel

private theorem interpolationMoments_9_18_L21 : interpolationMomentsCheck 9 21 = true := by decide +kernel

private theorem interpolationMoments_9_18 :
    (List.range 4).all (fun d=>interpolationMomentsCheck 9 (18+d))=true := by
  change (interpolationMomentsCheck 9 18 && (interpolationMomentsCheck 9 19 && (interpolationMomentsCheck 9 20 && (interpolationMomentsCheck 9 21 && true)))) = true
  simp only [interpolationMoments_9_18_L18, interpolationMoments_9_18_L19, interpolationMoments_9_18_L20, interpolationMoments_9_18_L21, Bool.true_and]

private theorem interpolationMoments_10_20_L20 : interpolationMomentsCheck 10 20 = true := by decide +kernel

private theorem interpolationMoments_10_20_L21 : interpolationMomentsCheck 10 21 = true := by decide +kernel

private theorem interpolationMoments_10_20 :
    (List.range 2).all (fun d=>interpolationMomentsCheck 10 (20+d))=true := by
  change (interpolationMomentsCheck 10 20 && (interpolationMomentsCheck 10 21 && true)) = true
  simp only [interpolationMoments_10_20_L20, interpolationMoments_10_20_L21, Bool.true_and]

private theorem interpolationMoments_of_range (q a n L : ℕ)
    (hc : (List.range n).all (fun d=>interpolationMomentsCheck q (a+d))=true)
    (hlo : a≤L) (hhi : L<a+n) :
    interpolationMomentsCheck q L=true := by
  have h := List.all_eq_true.mp hc (L-a) (List.mem_range.mpr (by omega))
  simpa only [show a+(L-a)=L by omega] using h

/- The finite exactness check is deliberately split into small length
chunks so the kernel need not retain a monolithic reduction trace. -/
theorem interpolationMoments_checked :
    interpRows.all (fun r => (interpLengths r).all (interpolationMomentsCheck r.q)) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro L hL
  have hh := (interpLengths_mem r L).mp hL
  simp only [interpRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num [interpStart] at hh
    by_cases hb0 : L<15
    · exact interpolationMoments_of_range 3 10 5 L interpolationMoments_3_10 (by omega) (by omega)
    · by_cases hb1 : L<20
      · exact interpolationMoments_of_range 3 15 5 L interpolationMoments_3_15 (by omega) (by omega)
      · by_cases hb2 : L<25
        · exact interpolationMoments_of_range 3 20 5 L interpolationMoments_3_20 (by omega) (by omega)
        · by_cases hb3 : L<30
          · exact interpolationMoments_of_range 3 25 5 L interpolationMoments_3_25 (by omega) (by omega)
          · by_cases hb4 : L<35
            · exact interpolationMoments_of_range 3 30 5 L interpolationMoments_3_30 (by omega) (by omega)
            · by_cases hb5 : L<40
              · exact interpolationMoments_of_range 3 35 5 L interpolationMoments_3_35 (by omega) (by omega)
              · by_cases hb6 : L<45
                · exact interpolationMoments_of_range 3 40 5 L interpolationMoments_3_40 (by omega) (by omega)
                · by_cases hb7 : L<50
                  · exact interpolationMoments_of_range 3 45 5 L interpolationMoments_3_45 (by omega) (by omega)
                  · by_cases hb8 : L<55
                    · exact interpolationMoments_of_range 3 50 5 L interpolationMoments_3_50 (by omega) (by omega)
                    · exact interpolationMoments_of_range 3 55 5 L interpolationMoments_3_55 (by omega) (by omega)
  · norm_num [interpStart] at hh
    by_cases hb0 : L<15
    · exact interpolationMoments_of_range 4 10 5 L interpolationMoments_4_10 (by omega) (by omega)
    · by_cases hb1 : L<20
      · exact interpolationMoments_of_range 4 15 5 L interpolationMoments_4_15 (by omega) (by omega)
      · by_cases hb2 : L<25
        · exact interpolationMoments_of_range 4 20 5 L interpolationMoments_4_20 (by omega) (by omega)
        · exact interpolationMoments_of_range 4 25 3 L interpolationMoments_4_25 (by omega) (by omega)
  · norm_num [interpStart] at hh
    by_cases hb0 : L<15
    · exact interpolationMoments_of_range 5 10 5 L interpolationMoments_5_10 (by omega) (by omega)
    · by_cases hb1 : L<20
      · exact interpolationMoments_of_range 5 15 5 L interpolationMoments_5_15 (by omega) (by omega)
      · exact interpolationMoments_of_range 5 20 2 L interpolationMoments_5_20 (by omega) (by omega)
  · norm_num [interpStart] at hh
    by_cases hb0 : L<17
    · exact interpolationMoments_of_range 6 12 5 L interpolationMoments_6_12 (by omega) (by omega)
    · exact interpolationMoments_of_range 6 17 3 L interpolationMoments_6_17 (by omega) (by omega)
  · norm_num [interpStart] at hh
    by_cases hb0 : L<19
    · exact interpolationMoments_of_range 7 14 5 L interpolationMoments_7_14 (by omega) (by omega)
    · exact interpolationMoments_of_range 7 19 1 L interpolationMoments_7_19 (by omega) (by omega)
  · norm_num [interpStart] at hh
    exact interpolationMoments_of_range 8 16 4 L interpolationMoments_8_16 (by omega) (by omega)
  · norm_num [interpStart] at hh
    exact interpolationMoments_of_range 9 18 4 L interpolationMoments_9_18 (by omega) (by omega)
  · norm_num [interpStart] at hh
    exact interpolationMoments_of_range 10 20 2 L interpolationMoments_10_20 (by omega) (by omega)

theorem interpolationMoment_exact (r : InterpRow) (hr : r∈interpRows)
    (L : ℕ) (hL : L∈interpLengths r) (n : ℕ) (hn : n≤2*L/r.q) :
    interpolationFunctional r.q L (fun j => reflectedPower L j n)=reflectedPower L 0 n := by
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp interpolationMoments_checked r hr) L hL
  unfold interpolationMomentsCheck at hc
  have he := of_decide_eq_true (List.all_eq_true.mp hc n
    (List.mem_range.mpr (by omega)))
  simpa only [interpolationFunctional,List.map_map,Function.comp_def] using he


end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationMoments_checked
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationMoment_exact
