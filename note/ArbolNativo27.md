# Aplicación de los teoremas del árbol histórico

La plantilla `checks/rank_from_invoices27.lean.in` importa únicamente `Closure23`. Se puede comprobar en cuanto esté compilado el árbol histórico original, antes de incorporar los programas de la revisión 27. Con Lean 4.28.0 y las dependencias originales en `LEAN_PATH`, ejecutar desde la raíz del repositorio

```bash
bash checks/rank_native27.sh "$historico" "$salida_vacia"
```

El directorio `historico` debe contener `Closure23.olean`. El módulo resultante `RankFromInvoices27` ofrece tres aplicaciones.

| Teorema | Datos además de la cobertura | Demostración |
| --- | --- | --- |
| `OddCoverNative27.exact20` | `Initial23` y `OddCoverDirect20.Later20` | Compone `initial21` con `initial_sound` y aplica `rank_ten20`. |
| `OddCoverNative27.from_invoices` | `Initial23` y `Later18` | Aplica `later_iff.mpr` y después `exact20`. |
| `OddCoverNative27.via23` | `Initial23` y `Later21` | Aplica `rank_ten23`. |

Si también se dispone de `Stage27.olean` compilado sobre esas mismas declaraciones originales, se puede comprobar la segunda plantilla con una carpeta de salida nueva

```bash
bash checks/rank_native27.sh "$historico" "$otra_salida_vacia" "$stage_nativo"
```

El teorema `OddCoverNative27.rank_exact` consume `Stage27.initial` y `Stage27.later20 h` y deja como hipótesis de cálculo `h : Later27.OpenSpatial`. El teorema `OddCoverNative27.rank_via23` consume `Stage27.initial` y `Stage27.later21 h hm` y requiere además `hm : OddCoverIntegration27.MiddleMargin`. Ambos concluyen `10 ≤ (Finset.univ.lcm m).primeFactors.card` para la cobertura dada.

## Separación de los entornos

La extracción aislada vuelve a declarar constantes históricas como `OddCoverShape.Frame` y `OddCoverClosure23.Initial23`. El árbol nativo ya contiene esas declaraciones. Lean rechaza los nombres duplicados aunque sus definiciones coincidan. Además, la extracción usa una abreviatura para la estructura de reservas. Para la segunda plantilla hay que recompilar las dependencias de `Stage27` conservando una sola definición de cada nombre histórico. El script no realiza esa recompilación.

En esta revisión se verificó la composición de los cinco términos por separado frente a sus firmas, con los enlaces históricos y las entradas de `Stage27` como argumentos explícitos de la prueba de tipos. Las plantillas nativas quedan pendientes de una compilación conjunta. `GENERATE_ONLY=1` solo prepara los dos archivos de Lean y no verifica teoremas.
