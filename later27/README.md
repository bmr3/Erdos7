# Comparaciones posteriores de la revisión 27

El espacio de nombres es `Later27`. Ejecutar después de compilar `Stage26`, con su mismo `LEAN_PATH`.

```bash
bash "$root/later27/check27.sh" "$initial" "$totals" "$later"
```

Con `KERNEL_ONLY=1` el script se detiene tras los 19 módulos independientes de la evaluación nativa. La ejecución completa añade cuatro módulos. `LATER27_BUILD` permite elegir otro directorio de salida y `LATER27_SOURCE` indica una raíz alternativa con los originales de `Lean`.

## Pruebas en el kernel

- `move_spatial` transporta el precio bajo con su marca, los 39 máximos y la tarifa alta. Verifica la forma, los índices de las celdas observadas, los pesos, las marcas y la igualdad de los segmentos de los importes empaquetados. La inducción de `spatial_all` solo transporta desde vértices de índice menor.
- `CountRoute27` comprueba los testigos producidos por `routes27.py`. Las transposiciones permiten omitir 8 260 vértices intermedios, 12 012 principales y 896 secundarios. Son 21 168 posiciones en conjunto. Cada paso identifica dos filas de 28 posiciones. Los importes coinciden para todos los componentes.
- `gap_closed` deduce una tarifa seleccionada a partir del máximo alto cuando su importe cubre el máximo certificado. `Gaps` conserva las comparaciones con importe estrictamente menor. Este argumento solo usa las cotas geométricas y no asegura que los importes menores sean suficientes.
- `restore_tests` deduce `Stage26.LaterTests` de `Smaller`. `restore_fewer` hace lo propio con `Fewer` y las dos hipótesis `Proven134` y `Main134`.
- `spatial134` demuestra la suficiencia del cálculo para la continuación 33, etiqueta 134 y componente 34. Se separan las masas de rama, fila, columna y bloque para las ocho proyecciones permitidas. Se conserva la misma marca en las 108 capas. `reaches` justifica conservar solo los vectores de seis coordenadas no dominados. `quick_eq` identifica el evaluador compilable con el comprobador demostrado. Los pesos uniformes se verifican en `middle_weights` y `pure_aligned`.

## Evaluación nativa

`Fast134.lean` importa únicamente `Init`. El script genera el código C mediante Lean y lo compila con `leanc`. `AllNumbers27` y `Ordinary13427` usan `native_decide` para evaluar las clases. Por ello `all134`, `main134` y sus consecuencias dependen de `Lean.ofReduceBool` y `Lean.trustCompiler`. El registro `Later27.log` contiene las dependencias impresas por Lean.

| Familia | Filas de pesos uniformes | Clases | Máximos certificados |
| --- | ---: | ---: | ---: |
| Intermedia | 209 | 92 | 29 260 |
| Principal | 185 | 85 | 25 900 |
| Total | 394 | 177 | 55 160 |

Cada máximo cubre las 280 marcas. Los recuentos incluyen las diez filas de la revisión 26 y se solapan con las posiciones omitidas por simetría. El recuento nativo de `GapNative27` reduce de 206 360 a 110 235 las comparaciones seleccionadas con marca visible en este esquema. La prueba de `restore_tests` no depende de ese recuento.

El criterio antiguo `Gaps` es demasiado exigente cuando el generador termina antes de escribir un campo. [Repair27](../Lean/Repair27.lean) y [Discount27](../independent27/Discount27.lean) resuelven ese problema. [Zipped27](../Lean/Zipped27.lean) combina las cotas anteriores sin usar `Gaps`. Los resultados adicionales de las tarifas bajas y los verificadores restantes se describen en [Cierre27](../note/Cierre27.md).
