# Integración con las revisiones 18, 20, 21 y 23

## Alcance comprobado

Se reconstruyeron 25 módulos con Lean 4.28.0 a partir de las declaraciones de 78 fuentes históricas y de siete módulos nuevos. Las huellas de `certificates/Original27.sha256` se contrastaron con la revisión `cfaaa248e097ec004da3b07c32abbf9b674868ac`. La salida de Lean y la repetición de `Rank27` con `leanchecker` constan en `logs/Historical27.log`. Esta compilación aislada no recompila todo el árbol de `Closure23`.

El generador conserva los cuerpos de las declaraciones históricas, sustituye las importaciones por las dependencias disponibles y reutiliza `OddCoverTail26.OddCoverReserve.Entry` como abreviatura de la estructura de reservas. El núcleo comprueba la compatibilidad de ambas listas de reservas y los índices de las celdas activas.

| Resultado | Contenido y premisas |
| --- | --- |
| `exact_jobs` | De `InitialBills` y `SplitOrigins` obtiene `Common` y `Separate` con la tabla histórica de `OddCoverSum21.budget`. |
| `to_initial23` | Usa el sentido directo de `ColumnsTransfer`, la especialización de `OddCoverBatch21.columns_iff`. |
| `bill_match` | Identifica la factura `billN` con el coste desglosado para reservas y reglas compatibles. Incluye los factores de los dos cortes, los 39 perfiles y la cola. |
| `to_later18` | A partir de `Stage26.Bills` recupera las tres familias originales, incluidas las opciones ocultas y cada posición secundaria admitida. |
| `to_later20` | Aplica `later_iff`, recompilado con el transporte de filas de `DirectMove20` y `DirectRows20`. |
| `margin_iff` | Dado `Later20`, demuestra que `Corner.Remaining21` equivale a `MiddleMargin`. |
| `to_later21` | Usa `Stage26.Bills` y `MiddleMargin`. |

El módulo aparte `Repair27` permite probar el campo secundario de `Stage26.Bills` a partir de `Spatial` y `Repair27.Budget`. Cuando la parte fija y la tarifa máxima ya caben en el límite, el descuento solo puede bajar el coste. Para las demás columnas visibles se compara la expresión multiplicada por 7 con el límite multiplicado por 7. El argumento contempla el redondeo de la resta natural y deja intactas las columnas con marca oculta.

## Dos caminos hacia el rango

En [Stage27](../Lean/Stage27.lean) ya se proporcionan las pruebas de la parte inicial, incluida la equivalencia de columnas para el presupuesto usado. La vía de las facturas exactas `rank_exact27` utiliza `InitialBills`, `SplitOrigins`, `Stage26.Bills` y tres enlaces históricos explícitos. El último argumento es una cobertura `c : OddCoverBridge.Cover a m`. La conclusión es `10 ≤ (Finset.univ.lcm m).primeFactors.card`.

| Premisa aislada | Término correspondiente en el árbol completo |
| --- | --- |
| `ColumnsTransfer` | `OddCoverBatch21.columns_iff OddCoverSum21.budget` |
| `InitialTransfer` | `fun h => OddCoverClosure21.initial_sound (OddCoverClosure23.initial21 h)` |
| `Rank20` | `OddCoverClosure20.rank_ten20` |
| `Rank23` | `OddCoverClosure23.rank_ten23` |

Para invocar directamente el enunciado de la revisión 23, `rank_via23` usa las mismas tres premisas de facturación, `MiddleMargin`, `ColumnsTransfer` y `Rank23`. En los vértices medios la revisión 21 sustituye los dos precios iniciales por cotas de esquinas e interiores. La diferencia positiva entre esos dos precios y los precios exactos debe caber en el margen de la clase. El lema `exact_gap` cancela los 39 perfiles y la cola, iguales en ambas facturas. La ruta de la revisión 20 evita esta condición adicional.

Los dos enunciados de `Rank27` son condicionales. La salida de `#print axioms` describe las dependencias lógicas de sus pruebas y no certifica las premisas que figuran en sus firmas. Los módulos posteriores pueden aportar pruebas de esas premisas.

## Reproducción

Con los módulos compilados de `Stage26` y sus dependencias en `LEAN_PATH`, ejecutar desde el repositorio completo

```bash
REPLAY=1 bash checks/historical27.sh "$stage" "$destino_vacio"
```

El segundo argumento es opcional. Si se omite, se conserva la compilación en la carpeta del primer argumento. Con `GENERATE_ONLY=1` se comprueban las entradas y el código generado sin invocar Lean. Los módulos históricos generados deben convivir con la extracción de la revisión 26. Importarlos junto al árbol nativo completo duplicaría declaraciones.

Para verificar por separado la regla de las columnas secundarias, compilar `Lean/Repair27.lean` con `LeafBills26` y sus dependencias en `LEAN_PATH`.
