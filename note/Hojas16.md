# Cobertura secundaria de las tres claves especiales

Las claves tienen forma 2, vértice inicial 47 y código de 7 igual a 11, 151 o 207. Para cada una hay 16 × 16 × 280 combinaciones posibles de los dos cortes y el código de 49. El teorema `OddCoverSecondary.covered` cubre las 215 040 combinaciones con una lista explícita de 107 registros. En cada combinación prueba que hay un registro compatible cuyo mínimo declarado es al menos 800 000 y cuya razón declarada cumple las cotas de la tabla.

| Código de 7 | Cota del numerador con denominador 1 000 000 000 |
|---|---:|
| 11 | 999 997 184 |
| 151 | 999 975 870 |
| 207 | 999 999 610 |

[LeafData16.lean](../Lean/LeafData16.lean) contiene 18 registros de proyección y 89 terminales. El valor 17 indica un corte libre y 280 una marca libre. Cinco registros guardan un vector de 280 numeradores en bloques de 32 bits, empezando por el menos significativo. Los otros 102 guardan un solo numerador. Si una fila cubre varias marcas con un vector, la prueba usa la entrada correspondiente a cada marca.

[LeafScan16.lean](../Lean/LeafScan16.lean) comprueba en el kernel las dos proyecciones de 280 posiciones y los 868 estados terminales reducidos. [LeafCover16.lean](../Lean/LeafCover16.lean) demuestra la cobertura completa con estos controles. El teorema `picked` también recupera la fila de pesos correspondiente, su validez y su pertenencia a la auditoría de reservas.

[LeafRule16.lean](../Lean/LeafRule16.lean) construye la regla para la fila elegida. Usa la puntuación del código de 7 y, si el registro fija la marca de 49, también su puntuación. El resultado `special_of_leaf_upper` prueba que basta verificar `LeafUpper16` para obtener `Regime16 special16`. La cota inferior de los fondos ya se deduce de los pesos mediante `OddCoverGap.uniform`.

**Queda abierta la desigualdad espacial** que relaciona cada numerador declarado con el coste definido en Lean. Para cada selección válida y cada uno de los 140 vértices residuales, `LeafUpper16` pide que mil millones de veces `fullCost` sea a lo sumo el numerador multiplicado por `supportMass`. Los números transferidos desde Python permiten demostrar la cobertura y las comparaciones entre enteros. Su relación con el coste matemático requiere una prueba adicional.

## Reproducción

Desde la raíz del repositorio, con un resumen generado por `primary16.py --summary`, se puede comprobar la transferencia de los datos con

```sh
python3 exact/leaves16.py exact/summary16.json --check
```

La opción `--jsonl` acepta los 107 registros secundarios a razón de uno por línea. Sin `--check` se regenera el módulo de datos.
