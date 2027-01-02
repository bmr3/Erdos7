# Verificación de tarifas posteriores

Con los directorios de compilación de la revisión 25 disponibles, el punto de entrada es

```bash
bash later26/check26.sh "$initial" "$totals"
```

El primer directorio debe contener `LocalMax25.olean`, `LaterGeo25.olean` y `LaterChecked25.olean`. El segundo debe contener `AllTotals25.olean` y sus dependencias. El script utiliza Lean 4.28.0 y el mismo entorno de Mathlib que la revisión 25. La variable opcional `LATER26_BUILD` conserva los módulos compilados. `LATER26_SOURCE` permite indicar otra raíz del proyecto con el subdirectorio `Lean`.

## Resultado

El espacio de nombres es `OddCoverTail26`. La numeración de componentes y continuaciones empieza en cero.

- `lookup`, `lookup_injective` y `lookup_surjective` verifican en las seis formas la biyección entre celdas activas e índices de las palabras de pesos, incluidas la fila, la columna y el bloque. `entry_limits` verifica la forma y el rango del primer vértice de todas las entradas.
- `slope_ok` calcula las tres pendientes 1 280 246 925, 1 377 820 778 y 1 541 158 670 a partir de las dos tarifas básicas y las 39 continuaciones. `tailMid`, `tailMain` y `tailSecondary` vinculan las claves y los pesos a las filas originales y demuestran la igualdad exacta del componente 40 con `tail e` en las 140 posiciones de las 209 filas intermedias, las 1 900 principales y las 107 secundarias. Las filas secundarias sirven a 1 502 columnas.
- `middle26`, `main26` y `secondary26` usan esa igualdad en las tres comparaciones de la revisión 25. `Spatial` aún pide la comparación de los componentes 0 a 39 y de la tarifa alta. La familia secundaria conserva también su requisito sobre la marca seleccionada cuando procede.
- `linear` reduce la continuación con etiqueta 134 en una celda con pesos (0, 1000, 0) a 41 309 500 por el exceso sobre 1. `bound` mayoriza cada candidato por las sumas sobre la rama, la fila, la columna, el bloque y el tope de una celda. `paid_peak` usa los seis casos del numerador y los 108 pares de capas, con redondeo independiente de cada par y con la rama fija hasta después de sumar.
- `tariff134` y `tariff134Four` prueban la cota del máximo para la continuación 33, componente 34 del certificado. `at_mark` y `at_markFour` la especializan en cualquier marca. Cubren las claves 69327, 72267, 73107 en la forma 1 y 157379, 169559, 169699, 185379, 185939, 189159, 189439 en la forma 4. Son 1 400 cotas de máximos y 392 000 comparaciones por marca.

- `ten_tariff134` reúne las diez claves. `middleTen` inserta ambos componentes 34 y 40 en la comparación de las columnas intermedias correspondientes. Su premisa `Remaining` exige las otras 39 cotas de componentes y la cota alta.

## Alcance de la comprobación

`extract26.py` extrae definiciones de los trece archivos originales identificados en `INPUTS.sha256` para trabajar en un espacio de nombres aislado. `batches.py` propone los datos numéricos. Los archivos generados se comprueban contra `GENERATED.sha256`. El kernel verifica las comparaciones y la coincidencia con los componentes empaquetados mediante `decide +kernel` y pruebas generales en Lean.

La ley entera definida en `site` usa esos datos, los factores geométricos, el descuento y los redondeos por parámetro. Todavía falta identificarla por un teorema con toda la construcción analítica histórica, justificar las demás tarifas y completar la integración final con las hipótesis de rango. Estos módulos por sí solos no demuestran la cota diez.
